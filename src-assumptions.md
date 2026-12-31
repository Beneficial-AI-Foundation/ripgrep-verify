# Extraction Assumptions & Audit Record (`ripgrep` Stage 1)

- **Source revision:** `496a9db8afade4e21334133af92fabff15f7cf4e` (default Cargo features)
- **Toolchain pin:** Charon `0.1.315` (`454586e9b770231e66d2062993e632dfc06463e2`), Aeneas `nightly-2026.11.09-5a392f4` (`5a392f4b80a4d0d05abc240eb2a7fa70622a9a35`), Lean `v4.35.0`, Rust `nightly-2026-09-17`, FVS `3.1.0-rc1`
- **Observer set:** Return values, error variants as callers match them, observable I/O and external effects (including `log::*` stderr records, `Debug`/`Display` output, drop order, and capacity-overflow panics), and panic occurrence. Not observed: internal allocations/inlining/performance, panic file/line locations, and private helper structure.
- **Extraction build:** `lake build` passes with **0 errors, 0 warnings, 0 `sorry`s** across all 9 generated Lean modules (`83,380` lines, `2,275` transparent local Rust functions).

## 1. Extracted Lean Modules

| Module | Crate / Binary | Generated File | Lines | Local Transparent Fns | Local Opaque Fns | Total Axioms | Publication Mode |
|---|---|---|---:|---:|---:|---:|---|
| `Ripgrep.Extraction.Globset.Globset` | `globset` | `Ripgrep/Extraction/Globset/Globset.lean` | 11,892 | 263 | 11 | 176 | Engine `publish` (leaf) |
| `Ripgrep.Extraction.GrepMatcher.GrepMatcher` | `grep_matcher` | `Ripgrep/Extraction/GrepMatcher/GrepMatcher.lean` | 2,851 | 130 | 5 | 29 | Engine `publish` (leaf) |
| `Ripgrep.Extraction.GrepCli.GrepCli` | `grep_cli` | `Ripgrep/Extraction/GrepCli/GrepCli.lean` | 5,124 | 130 | 19 | 189 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.GrepPcre2.GrepPcre2` | `grep_pcre2` | `Ripgrep/Extraction/GrepPcre2/GrepPcre2.lean` | 2,212 | 58 | 1 | 79 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.GrepSearcher.GrepSearcher` | `grep_searcher` | `Ripgrep/Extraction/GrepSearcher/GrepSearcher.lean` | 11,577 | 279 | 32 | 148 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.GrepPrinter.GrepPrinter` | `grep_printer` | `Ripgrep/Extraction/GrepPrinter/GrepPrinter.lean` | 18,176 | 501 | 21 | 202 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.GrepRegex.GrepRegex` | `grep_regex` | `Ripgrep/Extraction/GrepRegex/GrepRegex.lean` | 8,402 | 222 | 5 | 247 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.Ignore.Ignore` | `ignore` | `Ripgrep/Extraction/Ignore/Ignore.lean` | 16,913 | 518 | 72 | 352 | Standalone verbatim (unstitched; see Section 2) |
| `Ripgrep.Extraction.RgCorePure.RgCorePure` | `rg` | `Ripgrep/Extraction/RgCorePure/RgCorePure.lean` | 6,233 | 174 | 20 | 152 | Standalone verbatim (`--start-from` pure subset) |

## 2. Known FVS `3.1.0-rc1` Engine Blockers & Unextracted Scope

1. **`grep` Facade Crate (`crates/grep/src/lib.rs`, 0 local Rust declarations):**
   - `crates/grep/src/lib.rs` consists solely of `pub extern crate` re-exports of `grep_cli`, `grep_matcher`, `grep_printer`, `grep_regex`, `grep_searcher` (and feature-gated `grep_pcre2`).
   - Charon succeeds with an empty crate-local LLBC; Aeneas emits a `translation.json` naming 0 Lean files, which FVS `3.1.0-rc1` (`fvs-extract-patches.mjs:2988`) hard-refuses with `translation.json names no generated Lean file`.
   - Per owner ruling, `grep` remains in target scope with no synthetic dummy declarations and no engine weakening; all underlying crates are extracted individually.
2. **Multi-Crate Stitching Incompatibility (`fvs-extract-patches.mjs:3440-3530` vs Aeneas `nightly-2026.11.09-5a392f4`):**
   - All 6 consumer library crates (`grep_cli`, `grep_pcre2`, `grep_searcher`, `grep_printer`, `grep_regex`, `ignore`) pass Charon, Aeneas, and standalone Lean `v4.35.0` cleanly (`0` errors, `0` warnings), but FVS `3.1.0-rc1` `publish` stitching refuses them due to four structural mismatches:
     1. *Per-crate namespaces for shared external `std`/`core` types:* e.g., `globset.std.path.Path` vs `grep_cli.std.path.Path` are distinct Lean axioms rejected by both `compareSignatures` and Lean `isDefEq`.
     2. *Consumer re-emission of provider traits, matched enums, and trait-impl dictionaries:* Aeneas emits local `structure`/`inductive`/`def` declarations (`grep_matcher.Matcher`, `grep_matcher.Captures`, `globset.ErrorKind`, `*.Insts.CoreFmtDebug`, etc.) in consumer modules, refused by `fvs-extract-patches.mjs:3474`.
     3. *Trait-method Rust path format mismatch:* consumer `@[rust_fun]` emits `{Trait<Type>}::method` while provider doc comments emit `{impl Trait for Type}::method`, refused by `fvs-extract-patches.mjs:3496`.
     4. *Struct-field vs method Lean name disambiguation:* provider `Globset.lean` disambiguates `GlobSet.impl.len` / `Error.impl.kind`, whereas consumer `Ignore.lean` emits `axiom globset.GlobSet.len` / `globset.Error.kind`.
   - Accordingly, the 6 consumer crates are published verbatim from Aeneas output as standalone modules, and all cross-crate provider axioms remain explicitly open:
     - `grep_cli` -> `globset`: `14` Lean axioms
     - `grep_pcre2` -> `grep_matcher`: `6` Lean axioms
     - `grep_printer` -> `grep_matcher`: `14` Lean axioms
     - `grep_printer` -> `grep_searcher`: `27` Lean axioms
     - `grep_regex` -> `grep_matcher`: `25` Lean axioms
     - `grep_searcher` -> `grep_matcher`: `23` Lean axioms
     - `ignore` -> `globset`: `25` Lean axioms
     - `rg` -> `grep_cli`: `4` Lean axioms
     - `rg` -> `grep_printer`: `8` Lean axioms
     - `rg` -> `grep_searcher`: `3` Lean axioms
     - `rg` -> `ignore`: `9` Lean axioms
3. **`crates/core/` (`rg` binary) Unextracted CLI Shell (~12,800 LOC):**
   - `Ripgrep/Extraction/RgCorePure/RgCorePure.lean` extracts 174 transparent pure-logic functions across 11 `--start-from` roots (`flags::defs::convert`, `flags::lowargs`, `flags::config`, `haystack`, `messages`, `flags::doc::version`, `flags::hiargs::{stats, suggest_*}`).
   - The remaining CLI shell (`main.rs`, `search.rs`, `logger.rs`, `flags/{mod,parse}.rs`, `flags/defs.rs` static `&'static [&'static dyn Flag]` table, `flags/doc/{help,man,mod}.rs`, `flags/complete/*`, and `flags/hiargs.rs` OS/mmap/`Box<dyn Iterator>` glue) is unextracted.

## 3. Ratified Translation Patches (54 Patches)

All 54 patches live in `translation-patches/` (listed in `translation-patches/series`), apply cleanly in order, and undo to the exact starting source tree (`verify-restore` PASS). Every patch passed independent adversarial review and `tstack-council` ratification (48 unanimous 3/3; 6 ratified 2/3 majority with dissents explicitly disclosed below).

### Majority-Council Dissent Disclosures (6 Patches)

- **`patch-file: 0018-globset-glob.patch`:** Ratified 2/3 majority (Codex dissent): recursive descent on deeply nested glob expressions may hit stack limits on 256 KiB AArch64 debug threads (all standard/release stacks unaffected).
- **`patch-file: 0019-globset-lib-pathutil.patch`:** Ratified 2/3 majority (Codex dissent): 1-column shift in synthetic `Location::caller()` column for `Candidate::new` (`lib.rs:649:50` -> `649:49`).
- **`patch-file: 0024-grep-searcher-core-glue-mod.patch`:** Ratified 2/3 majority (Codex dissent): synthetic `#[track_caller]` `Location::caller()` reflection shift on `search_reader` / `decoder_opaque::fill_line_buffer`.
- **`patch-file: 0029-grep-cli-decompress.patch`:** Ratified 2/3 majority (Codex dissent): synthetic `#[track_caller]` `impl AsRef<OsStr>` `Location::caller()` line reflection shift (`141` -> `645`) inside `collect_os_args`.
- **`patch-file: 0036-ignore-dir.patch`:** Ratified 2/3 majority (Codex dissent): eager single-invocation evaluation of all 6 matcher levels preserves sequential/single-threaded behavior 100%, but under concurrent multi-threaded matching on shared `Ignore`, concurrent mid-match `Pool.owner` acquisition interleaving order can differ; also notes `compiled_cache::*` opaque scope.
- **`patch-file: 0044-grep-printer-hyperlink.patch`:** Ratified 2/3 majority (Codex dissent): synthetic `#[track_caller]` `WriteColor::set_hyperlink` `Location::caller()` reflection shift (`termcolor/lib.rs:212` -> `663`/`683`).

### Complete Patch Table

| # | Patch File | Target Item | Files | SHA-256 | Council |
|---:|---|---|---|---|---|
| 1 | `patch-file: 0001-grep-matcher-find-cap-ref.patch` | `grep_matcher::interpolate::find_cap_ref` | `crates/matcher/src/interpolate.rs` | `202beaa1143448545fcc9ae4088bdef9e36eff0eb3a793db9b5581a548488273` | 3/3 unanimous |
| 2 | `patch-file: 0002-grep-matcher-interpolate-private-derives.patch` | `grep_matcher::interpolate::{CaptureRef, Ref}` | `crates/matcher/src/interpolate.rs` | `8ea2245da0928af464387166940710cbda5532f88741f1e820c42b0e30452cee` | 3/3 unanimous |
| 3 | `patch-file: 0003-grep-matcher-byteset-bitset-fields.patch` | `grep_matcher::{BitSet, ByteSet}` | `crates/matcher/src/lib.rs` | `6e0feaf1b71904c77cd18490a910d67d924810ca55896004a67a626a8a53ac9c` | 3/3 unanimous |
| 4 | `patch-file: 0004-grep-matcher-bitset-debug-fmt.patch` | `grep_matcher::{impl core::fmt::Debug for grep_matcher::BitSet}::fmt` | `crates/matcher/src/lib.rs` | `31057b4b9fe8cedaff3fd6066c8b08b68563d029262f55855d17845adc6f0735` | 3/3 unanimous |
| 5 | `patch-file: 0008-grep-matcher-captures-interpolate.patch` | `grep_matcher::Captures::interpolate` | `crates/matcher/src/interpolate.rs`, `crates/matcher/src/lib.rs` | `cd948fbdb05ab0ec45f5f87cf0a64afb7ac7349239212007a767b8756f236496` | 3/3 unanimous |
| 6 | `patch-file: 0005-grep-pcre2-map-err-closure.patch` | `grep_pcre2::matcher::{RegexMatcherBuilder::build_many, RegexMatcher::{find_at, try_find_iter, captures_at}}` | `crates/pcre2/src/matcher.rs` | `33723c1a293eab7684a5892a8c7ff2e67877c363e586b0d1aa79d0fbc61ffc48` | 3/3 unanimous |
| 7 | `patch-file: 0009-grep-pcre2-backslash-char.patch` | `grep_pcre2::matcher::has_uppercase_literal` | `crates/pcre2/src/matcher.rs` | `227fd1ade2d25d4c2595b2b7b84740bf6dc6dcce4cf31e1ceab671ca0a42b47c` | 3/3 unanimous |
| 8 | `patch-file: 0006-grep-pcre2-trace-helper.patch` | `grep_pcre2::matcher::RegexMatcherBuilder::build_many` | `crates/pcre2/src/matcher.rs` | `d0f05a74caa9526cc986a40d22f45bac6a28cb99a446fef9908774f96a95ec95` | 3/3 unanimous |
| 9 | `patch-file: 0010-grep-regex-ast-recursion-shadowing.patch` | `grep_regex::ast::AstAnalysis` | `crates/regex/src/ast.rs` | `b3c89bb80e807290977345c06f2ad6cfe3bd21fc91bfd0362d8ae63f80e4fc8b` | 3/3 unanimous |
| 10 | `patch-file: 0011-grep-regex-ban-check.patch` | `grep_regex::ban::check` | `crates/regex/src/ban.rs` | `9ca3cde7bad33d93c73b0c572a515b11db3e923ae737d6d16e528a0e1ecc7da0` | 3/3 unanimous |
| 11 | `patch-file: 0012-grep-regex-strip-recursion.patch` | `grep_regex::strip::strip_from_match_ascii` | `crates/regex/src/strip.rs` | `f057077a97ab07759ffb52bd201a2ee304221d245e0d31b0ac8dff2f9e7bd316` | 3/3 unanimous |
| 12 | `patch-file: 0013-grep-regex-non-matching-recursion.patch` | `grep_regex::non_matching::remove_matching_bytes` | `crates/regex/src/non_matching.rs` | `ad5b117c0a534eea5bbf6c8b90bb5384cb0a23bb82cd349501c6d946356cb679` | 3/3 unanimous |
| 13 | `patch-file: 0014-grep-regex-error-bstr-new.patch` | `grep_regex::error::{impl core::fmt::Display for grep_regex::error::Error}::fmt` | `crates/regex/src/error.rs` | `77123690c3684a0b00b4812bb733d554f5e826dfa533a812c5ea2c4a1582f652` | 3/3 unanimous |
| 14 | `patch-file: 0015-grep-regex-config.patch` | `grep_regex::config::{Config, ConfiguredHIR, has_line_terminator}` | `crates/regex/src/config.rs` | `281046898f42d25b9475443f50ef7d1752f85aebdc875e0ca5397c9b0712262b` | 3/3 unanimous |
| 15 | `patch-file: 0016-grep-regex-literal.patch` | `grep_regex::literal::{InnerLiterals, Extractor}` | `crates/regex/src/literal.rs` | `7f575a66711700ec9620d1d2650869adf365b64ca61887b1af5bd4c427fc2095` | 3/3 unanimous |
| 16 | `patch-file: 0017-grep-regex-matcher.patch` | `grep_regex::matcher::{RegexMatcherBuilder, RegexMatcher}` | `crates/regex/src/matcher.rs` | `1d5c1fdae755357fa717e72468a7907e8674e926560b53906c7e3612c10c0546` | 3/3 unanimous |
| 17 | `patch-file: 0018-globset-glob.patch` | `globset::glob::{Glob, GlobBuilder, Tokens, Token, Parser, bytes_to_escaped_literal}` | `crates/globset/src/glob.rs` | `2e30f598bb6066fdecbf487726ef2e60a0d3aca0d0cff0430926ec95182e22e4` | 2/3 majority (see above) |
| 18 | `patch-file: 0020-grep-searcher-lines.patch` | `grep_searcher::lines::{LineStep, without_terminator, preceding_by_pos}` | `crates/searcher/src/lines.rs` | `1f7d90cd2d9ccad105abfda2d1ca98eb8a0ee2b564d9ae68917b7297366af212` | 3/3 unanimous |
| 19 | `patch-file: 0021-grep-searcher-sink.patch` | `grep_searcher::sink::{SinkError, Sink, sinks::Lossy}` | `crates/searcher/src/sink.rs` | `44131c76c68e0118611d78427603a6b07025da3005f4cf858ac2dab314c3609d` | 3/3 unanimous |
| 20 | `patch-file: 0022-grep-searcher-mmap.patch` | `grep_searcher::searcher::mmap::MmapChoice::open` | `crates/searcher/src/searcher/mmap.rs` | `790f67782a6be5affae45db9d420de7607c7444cf8ec01869411f3c00361490d` | 3/3 unanimous |
| 21 | `patch-file: 0023-grep-searcher-line-buffer.patch` | `grep_searcher::line_buffer::{LineBuffer, LineBufferReader, replace_bytes}` | `crates/searcher/src/line_buffer.rs` | `c1737591ecc1826dd6ed43bb48db5fb92b0f9b325f7398e08ae603f95363e11c` | 3/3 unanimous |
| 22 | `patch-file: 0024-grep-searcher-core-glue-mod.patch` | `grep_searcher::searcher::{core, glue, mod}` | `crates/searcher/src/searcher/core.rs`, `crates/searcher/src/searcher/glue.rs`, `crates/searcher/src/searcher/mod.rs` | `00476114a3cfc2bb64ab6516f5546b9a4ce698b51783efb42d02fc5f92440515` | 2/3 majority (see above) |
| 23 | `patch-file: 0031-ignore-pathutil.patch` | `ignore::pathutil::file_name` | `crates/ignore/src/pathutil.rs` | `5a6af23148ac49a45e0d3b085b5a3eaa748e0c46535dcdc9ea6bbe7ec52f06b3` | 3/3 unanimous |
| 24 | `patch-file: 0019-globset-lib-pathutil.patch` | `globset::{GlobSet, Candidate, RegexSetStrategy, ExtensionStrategy, RequiredExtensionStrategy, escape, pathutil}` | `crates/globset/src/lib.rs`, `crates/globset/src/pathutil.rs` | `d6e94542746058f2552ac92d37903d8bbd51c8ed134704e922413dc762fd6075` | 2/3 majority (see above) |
| 25 | `patch-file: 0025-grep-cli-lib.patch` | `grep_cli::lib::{is_readable_stdin, io_err_other, io_err_msg, io_err_str}` | `crates/cli/src/lib.rs` | `605a0df3f80176dad40017c6c84ef5338fafa872c35ddf5b5df020d6ffa7be75` | 3/3 unanimous |
| 26 | `patch-file: 0026-grep-cli-human.patch` | `grep_cli::human::parse_human_readable_size` | `crates/cli/src/human.rs` | `1cd8c5214caa80a2320aad10d45fc95c760f5ef006278ba537e5e5b2ad7d8b80` | 3/3 unanimous |
| 27 | `patch-file: 0027-grep-cli-pattern.patch` | `grep_cli::pattern::{pattern_from_bytes, pattern_from_os, patterns_from_path, patterns_from_stdin}` | `crates/cli/src/pattern.rs` | `fff0755ce5c67924d96d1ab2af80079bdb259a8e5ca5a8dd595adc35fa9787b4` | 3/3 unanimous |
| 28 | `patch-file: 0028-grep-cli-process.patch` | `grep_cli::process::{CommandReader, CommandReaderBuilder}` | `crates/cli/src/process.rs` | `1c3fd46ad42b15f3fcab33e49d9e0b6c2af9f09e656146227355944ec1470851` | 3/3 unanimous |
| 29 | `patch-file: 0029-grep-cli-decompress.patch` | `grep_cli::decompress::{DecompressionMatcher, DecompressionReader, DecompressionReaderBuilder}` | `crates/cli/src/decompress.rs` | `bd87618cd59f18e2ae072ed03cc4d62be6d4732fc321435826a00a024bb1a623` | 2/3 majority (see above) |
| 30 | `patch-file: 0039-grep-printer-path.patch` | `grep_printer::path` | `crates/printer/src/path.rs` | `b13b581ea1a25064e12f11014e5e1c0aa15bcebe962e8811e74f8dcc8a9052ed` | 3/3 unanimous |
| 31 | `patch-file: 0040-grep-printer-stats.patch` | `grep_printer::stats::Stats` | `crates/printer/src/stats.rs` | `b27e30ff05ff5b6dd3b59e859761c96bced442363c39366b637a59fc9bdbf82e` | 3/3 unanimous |
| 32 | `patch-file: 0042-grep-printer-jsont.patch` | `grep_printer::jsont` | `crates/printer/src/jsont.rs` | `8c332d9d2f9e4c09c6636e57072717964bd1bb1cefad723c458471f73d8e2b35` | 3/3 unanimous |
| 33 | `patch-file: 0032-ignore-overrides.patch` | `ignore::overrides` | `crates/ignore/src/overrides.rs` | `8f4f8bf6bd9746f6dbe8a40c79c5d6070d6a66ff5da59555cda367e5ce47b420` | 3/3 unanimous |
| 34 | `patch-file: 0050-rg-core-flags-config.patch` | `rg::flags::config` | `crates/core/flags/config.rs` | `50da824668e14508d6fef8c1e08ac7561067fb0237c277d4a223f702ce5e2bb0` | 3/3 unanimous |
| 35 | `patch-file: 0052-rg-core-messages.patch` | `rg::messages` | `crates/core/messages.rs` | `86ae05303c5ec1bf1f95bb6a780037a274bc65691aae8c8c49c9b14c6e0bd2b9` | 3/3 unanimous |
| 36 | `patch-file: 0053-rg-core-flags-doc-version.patch` | `rg::flags::doc::version` | `crates/core/flags/doc/version.rs` | `0f9d67313ecd6b3f724ff613e5ab8dcf64f43cb9480eb971203be470bb743494` | 3/3 unanimous |
| 37 | `patch-file: 0054-rg-core-flags-hiargs.patch` | `rg::flags::hiargs (pure helpers)` | `crates/core/flags/hiargs.rs` | `f7e0241bc107dc6a16f66994391035da5953de970b70f6b63badec6aabe960a5` | 3/3 unanimous |
| 38 | `patch-file: 0033-ignore-types.patch` | `ignore::types` | `crates/ignore/src/types.rs` | `77182d6ae7bc01ec1879620494d523c336ef9ec2dbee205d4684a4730a7523eb` | 3/3 unanimous |
| 39 | `patch-file: 0034-ignore-gitignore.patch` | `ignore::gitignore` | `crates/ignore/src/gitignore.rs` | `253c559eed114f3bf898208041a3c89ca9b689a1148396321a9615de1bde6e1e` | 3/3 unanimous |
| 40 | `patch-file: 0035-ignore-incremental.patch` | `ignore::incremental` | `crates/ignore/src/incremental.rs` | `bca895eb9e6ba62107ee1b5d8894ceb3e3819616aeb9497c9948f61154c4b8ec` | 3/3 unanimous |
| 41 | `patch-file: 0038-grep-printer-color.patch` | `grep_printer::color` | `crates/printer/src/color.rs` | `915e175893b58d5b73422ef919f41fd2f745ad5a9ce8d84665bdfa76ebd14a2c` | 3/3 unanimous |
| 42 | `patch-file: 0041-grep-printer-counter.patch` | `grep_printer::counter` | `crates/printer/src/counter.rs` | `d296eb3d05bf58efebbddf3eee61585813e7ad3738115547bdd6143c9f15238d` | 3/3 unanimous |
| 43 | `patch-file: 0048-rg-core-flags-defs.patch` | `rg::flags::defs::convert` | `crates/core/flags/defs.rs` | `19f7b740e13a5a68d571274d919a7c1005d1c51c4121e0f860c0ad97d84f5668` | 3/3 unanimous |
| 44 | `patch-file: 0049-rg-core-flags-lowargs.patch` | `rg::flags::lowargs` | `crates/core/flags/lowargs.rs` | `c30be51ab6ead198cc562f9e25ff28e09a85fec68fdac9c0a02899f89198f8f8` | 3/3 unanimous |
| 45 | `patch-file: 0051-rg-core-haystack.patch` | `rg::haystack` | `crates/core/haystack.rs` | `fefa067d57e0708a8b48b3e2341cfd28b15a666d6dac964608d6c25012aca060` | 3/3 unanimous |
| 46 | `patch-file: 0043-grep-printer-util.patch` | `grep_printer::util` | `crates/printer/src/util.rs` | `398943f25877dacfdb53745fab3b1afc015bb6548ddf07bcc2f297668ff1be22` | 3/3 unanimous |
| 47 | `patch-file: 0044-grep-printer-hyperlink.patch` | `grep_printer::hyperlink` | `crates/printer/src/hyperlink/mod.rs` | `29020d1c0c334052580ed69203415342f8a64e84b5d82c64de74d54bc01c6c5a` | 2/3 majority (see above) |
| 48 | `patch-file: 0045-grep-printer-json.patch` | `grep_printer::json` | `crates/printer/src/json.rs` | `5cc3e70d0aafe8d90b4a6e529814341e2ea77e8f8f8c8710ece6f462a8c2ca90` | 3/3 unanimous |
| 49 | `patch-file: 0046-grep-printer-summary.patch` | `grep_printer::summary` | `crates/printer/src/summary.rs` | `ce21e9d8ac98aa272312c462d908f47b9e79acbd1e333f0756028b7fe4fc0359` | 3/3 unanimous |
| 50 | `patch-file: 0047-grep-printer-standard.patch` | `grep_printer::standard` | `crates/printer/src/standard.rs` | `26098f30e38f0fdbc11b086600464cd73b11a894a0a5985046d34949906c946f` | 3/3 unanimous |
| 51 | `patch-file: 0030-ignore-lib.patch` | `ignore::Error (lib.rs)` | `crates/ignore/src/lib.rs` | `fb39b6f41a5177d8e09793b2690ecf429fe5a661e13a966b892a26e1ffe70148` | 3/3 unanimous |
| 52 | `patch-file: 0036-ignore-dir.patch` | `ignore::dir` | `crates/ignore/src/dir.rs` | `7e09e67abad1707369c2aaf59a09afb87bc4efbd208dcacd0c6b0cf953dfcf8a` | 2/3 majority (see above) |
| 53 | `patch-file: 0037-ignore-walk.patch` | `ignore::walk` | `crates/ignore/src/walk.rs` | `c58ebacdab8a71c18dcc6b3e9eca7003529121a0d2a05202c31ac83436510a12` | 3/3 unanimous |
| 54 | `patch-file: 0055-grep-regex-shortest-match.patch` | `grep_regex::matcher::RegexMatcher::find_candidate_line` | `crates/regex/src/matcher.rs` | `ab653a0bfba30941ec202b5ecd164e2b2dd26dc433be493420b813993a9531fa` | 3/3 unanimous |

## 4. Opaque Charon Boundaries (`--opaque`, 157 Flags)

All 157 `--opaque` boundaries are recorded as `kind: "opaque", status: "open"` and remain unverified assumptions until reviewed or discharged:

### `globset` (10 flags)

- `globset::fmt_globset_debug`
- `globset::fmt_candidate_debug`
- `globset::glob::fmt_glob_debug`
- `globset::glob::fmt_glob_builder_debug`
- `globset::glob::fmt_tokens_debug`
- `globset::glob::fmt_token_debug`
- `globset::debug_glob_regex`
- `globset::debug_globset_built`
- `globset::path_to_bytes_lossy`
- `globset::peek_ext::*`

### `grep_matcher` (5 flags)

- `grep_matcher::format_bitset_debug`
- `grep_matcher::Matcher::replace`
- `grep_matcher::Matcher::replace_with_captures_at`
- `grep_matcher::Matcher::find_iter_at`
- `grep_matcher::Matcher::captures_iter_at`

### `grep_cli` (19 flags)

- `grep_cli::io_err_other`
- `grep_cli::io_err_msg`
- `grep_cli::io_err_str`
- `grep_cli::log_stdin_err`
- `grep_cli::log_stdin_res`
- `grep_cli::process::log_warn_err`
- `grep_cli::decompress::log_spawn_err`
- `grep_cli::decompress::log_resolve_err`
- `grep_cli::escape::escape`
- `grep_cli::escape::escape_os`
- `grep_cli::escape::unescape`
- `grep_cli::hostname::gethostname`
- `grep_cli::process::stderr_to_command_error`
- `grep_cli::process::child_take_stderr`
- `grep_cli::process::child_take_stdout`
- `grep_cli::process::child_read_stdout`
- `grep_cli::process::join_stderr_handle`
- `grep_cli::pattern::patterns_from_reader`
- `grep_cli::decompress::collect_os_args`

### `grep_pcre2` (1 flags)

- `grep_pcre2::matcher::trace_final_regex`

### `grep_searcher` (14 flags)

- `grep_searcher::line_buffer::alloc_error`
- `grep_searcher::sink::io_error_other`
- `grep_searcher::sink::dyn_error_impl`
- `grep_searcher::sink::mut_sink_impl`
- `grep_searcher::searcher::mmap::debug_madvise_path`
- `grep_searcher::searcher::mmap::debug_madvise`
- `grep_searcher::searcher::mmap::debug_open_path`
- `grep_searcher::searcher::mmap::debug_open`
- `grep_searcher::searcher::core::trace_fast_line`
- `grep_searcher::searcher::core::trace_slow_line`
- `grep_searcher::searcher::trace_opaque::*`
- `grep_searcher::searcher::encoding_opaque::*`
- `grep_searcher::searcher::decoder_opaque::*`
- `grep_searcher::searcher::decoder_opaque::priv_impl`

### `grep_printer` (39 flags)

- `grep_printer::counter::counter_write_all`
- `grep_printer::stats::stats_serde`
- `grep_printer::jsont::ser_message`
- `grep_printer::jsont::ser_begin`
- `grep_printer::jsont::ser_end`
- `grep_printer::jsont::ser_match`
- `grep_printer::jsont::ser_context`
- `grep_printer::jsont::ser_submatch`
- `grep_printer::jsont::ser_data`
- `grep_printer::util::nice_duration_serde`
- `grep_printer::json::write_json_message`
- `grep_printer::util::replacer_debug`
- `grep_printer::util::printer_path_debug`
- `grep_printer::util::nice_duration_display`
- `grep_printer::json::json_sink_debug`
- `grep_printer::summary::summary_sink_debug`
- `grep_printer::standard::standard_sink_debug`
- `grep_printer::util::find_all_matches_in_context`
- `grep_printer::util::count_matches_in_context`
- `grep_printer::util::replace_all_inner`
- `grep_printer::util::find_iter_at_in_context`
- `grep_printer::util::replace_with_captures_in_context`
- `grep_printer::util::path_to_bytes_lossy`
- `grep_printer::util::count_sink_match_lines`
- `grep_printer::util::sink_match_line_lens`
- `grep_printer::json::sink_match_line_term`
- `grep_printer::hyperlink::hyperlink_aliases`
- `grep_printer::hyperlink::find_alias_format`
- `grep_printer::hyperlink::format_alias_names`
- `grep_printer::hyperlink::log_canon_err`
- `grep_printer::hyperlink::log_no_leading_slash`
- `grep_printer::json::log_binary_quit`
- `grep_printer::summary::log_binary_quit`
- `grep_printer::standard::log_binary_quit`
- `grep_printer::json::json_sink_impl`
- `grep_printer::summary::summary_sink_impl`
- `grep_printer::standard::standard_sink_impl`
- `grep_printer::json::build_submatches_big`
- `grep_printer::standard::grapheme_preview_end`

### `grep_regex` (5 flags)

- `grep_regex::config::debug_fixed_strings`
- `grep_regex::literal::trace_msg`
- `grep_regex::literal::trace_seq`
- `grep_regex::literal::debug_fast_line`
- `grep_regex::matcher::trace_final_regex`

### `ignore` (44 flags)

- `ignore::io_err_other_str`
- `ignore::io_err_other_string`
- `ignore::clone_io_error`
- `ignore::fmt_error_debug`
- `ignore::fmt_error_display`
- `ignore::overrides::fmt_override_glob_debug`
- `ignore::types::fmt_type_glob_debug`
- `ignore::dir::fmt_ignore_match_debug`
- `ignore::dir::fmt_ignore_inner_debug`
- `ignore::dir::fmt_ignore_builder_debug`
- `ignore::walk::fmt_dir_entry_raw_debug`
- `ignore::walk::fmt_walk_builder_debug`
- `ignore::overrides::clone_override_glob_inner`
- `ignore::types::clone_type_glob_inner`
- `ignore::types::glob_file_type_def`
- `ignore::dir::clone_ignore_match_inner`
- `ignore::types::matches_pool`
- `ignore::types::matches_pool::*`
- `ignore::gitignore::matches_pool`
- `ignore::gitignore::matches_pool::*`
- `ignore::types::types_map`
- `ignore::types::types_map::*`
- `ignore::incremental::dirs_map`
- `ignore::incremental::dirs_map::*`
- `ignore::gitignore::file_io`
- `ignore::gitignore::file_io::*`
- `ignore::dir::read_first_line`
- `ignore::default_types::DEFAULT_TYPES`
- `ignore::types::add_default_types`
- `ignore::gitignore::log_opened_gitignore`
- `ignore::incremental::log_load_err`
- `ignore::dir::log_global_err`
- `ignore::dir::log_no_cwd`
- `ignore::walk::log_discovered_cwd`
- `ignore::walk::log_failed_cwd`
- `ignore::walk::log_skip_filesize`
- `ignore::walk::log_ignoring_entry`
- `ignore::walk::log_whitelisting_entry`
- `ignore::dir::compiled_cache`
- `ignore::dir::compiled_cache::*`
- `ignore::walk::dyn_cbs`
- `ignore::walk::dyn_cbs::*`
- `ignore::walk::parallel_walk`
- `ignore::walk::parallel_walk::*`

### `rg` (20 flags)

- `rg::flags::defs::convert::err_msg`
- `rg::flags::lowargs::bail_utf8_sep`
- `rg::flags::lowargs::bail_sort_err`
- `rg::flags::config::err_open_file`
- `rg::flags::config::err_line`
- `rg::flags::lowargs::unescape_bytes`
- `rg::flags::config::trim_bytes`
- `rg::flags::config::bytes_to_os_str`
- `rg::messages::path_to_bytes_lossy`
- `rg::messages::bytes_to_path_lossy`
- `rg::flags::config::log_no_config_env`
- `rg::flags::config::log_loaded_args`
- `rg::haystack::log_haystack_ignored`
- `rg::flags::config::emit_read_err`
- `rg::flags::config::emit_parse_err`
- `rg::haystack::emit_haystack_err`
- `rg::haystack::emit_haystack_ignore`
- `rg::flags::config::read_config_lines`
- `rg::flags::hiargs::str_contains`
- `rg::flags::hiargs::contains_banned_nul_msg`

## 5. External Dependency Boundaries

External third-party and standard-library crates referenced as Aeneas axioms across the 9 extracted modules (all recorded as `kind: "external", status: "open"`):

- **`Array`**: `ignore` (1)
- **`Bool`**: `globset` (2)
- **`BoxSlice`**: `grep_regex` (1)
- **`Char`**: `globset` (6), `grep_pcre2` (1), `grep_printer` (1), `grep_regex` (11)
- **`Isize`**: `grep_matcher` (1)
- **`Mut0T`**: `grep_searcher` (1)
- **`MutAT`**: `grep_printer` (2)
- **`Pair`**: `globset` (3), `ignore` (1)
- **`Shared0File`**: `grep_searcher` (1)
- **`Shared0SliceU8`**: `grep_searcher` (1)
- **`Shared0T`**: `globset` (2), `grep_cli` (2), `grep_pcre2` (2), `grep_printer` (2), `grep_regex` (2), `grep_searcher` (3), `ignore` (2), `rg` (2)
- **`SharedAM`**: `grep_printer` (2), `grep_searcher` (7)
- **`SharedAVec`**: `globset` (1), `grep_cli` (1), `ignore` (1)
- **`Slice`**: `globset` (4), `grep_pcre2` (1), `grep_printer` (2), `grep_regex` (2), `grep_searcher` (1), `ignore` (2), `rg` (1)
- **`SliceU8`**: `globset` (1), `grep_printer` (1), `grep_searcher` (1), `ignore` (1)
- **`Str`**: `globset` (4), `grep_cli` (4), `grep_pcre2` (4), `grep_printer` (5), `grep_regex` (2), `grep_searcher` (2), `ignore` (7), `rg` (4)
- **`U32`**: `globset` (1), `grep_matcher` (1), `grep_printer` (1), `grep_regex` (1)
- **`U64`**: `grep_cli` (1), `rg` (1)
- **`U8`**: `globset` (1), `grep_matcher` (1)
- **`Usize`**: `grep_matcher` (1), `grep_regex` (2), `grep_searcher` (1), `rg` (2)
- **`aho_corasick`**: `globset` (17)
- **`alloc`**: `globset` (36), `grep_cli` (13), `grep_matcher` (1), `grep_pcre2` (10), `grep_printer` (29), `grep_regex` (11), `grep_searcher` (10), `ignore` (27), `rg` (20)
- **`anyhow`**: `rg` (3)
- **`bstr`**: `globset` (1), `grep_printer` (4), `grep_regex` (3), `rg` (7)
- **`core`**: `globset` (34), `grep_pcre2` (4), `grep_printer` (47), `grep_regex` (18), `ignore` (58), `rg` (20)
- **`encoding_rs`**: `grep_searcher` (6)
- **`encoding_rs_io`**: `grep_searcher` (8)
- **`memchr_1`**: `grep_matcher` (1), `grep_searcher` (5), `ignore` (2)
- **`memmap2`**: `grep_searcher` (5)
- **`pcre2`**: `grep_pcre2` (38)
- **`regex_automata`**: `globset` (35), `grep_regex` (52), `ignore` (20)
- **`regex_syntax`**: `globset` (1), `grep_regex` (112)
- **`same_file`**: `ignore` (6)
- **`std`**: `globset` (16), `grep_cli` (83), `grep_pcre2` (12), `grep_printer` (15), `grep_searcher` (8), `ignore` (91), `rg` (48)
- **`termcolor`**: `grep_cli` (27), `grep_printer` (29)
- **`walkdir`**: `ignore` (25)
