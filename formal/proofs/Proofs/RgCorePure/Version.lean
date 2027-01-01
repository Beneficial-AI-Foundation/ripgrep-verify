import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Version Specifications for `RgCorePure` (`rg::flags::doc::version`)

Covers the formatting-independent version helpers (`sign`, `join_comma`,
`generate_pcre2`). The six `format!`-dependent functions (`generate_digits`,
`generate_short`, `features`, `compile_cpu_features`, `runtime_cpu_features`,
`generate_long`) are intentionally deferred because pinned Aeneas erases
`core::fmt::Arguments` to `Unit`.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.doc.version
open Specs.Utf8 Specs.Defs.RgCorePure

namespace rg.flags.doc.version

/-- **Spec theorem for `rg::flags::doc::version::sign`**

Returns `"+"` when `enabled = true` and `"-"` when `enabled = false`.
Claim: `exact`. -/
@[step]
theorem sign_spec (enabled : Bool) :
    sign enabled ⦃ (result : Str) =>
      result = if enabled then toStr "+" else toStr "-" ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::doc::version::join_comma`**

Joins a slice of representable Rust strings (`StringFitsUsize`) with `","`
whenever the joined UTF-8 byte length satisfies amortized Rust `String` growth
(`StringGrowFitsIsize`), returning `joinCommaModel xs.val`.
Claim: `conditional` on `h_elem`, `h_out`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem join_comma_spec (xs : Slice String)
    (h_elem : ∀ s ∈ xs.val, StringFitsUsize s)
    (h_out : StringGrowFitsIsize (joinCommaModel xs.val))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    join_comma xs ⦃ (result : String) =>
      result = joinCommaModel xs.val ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::doc::version::generate_pcre2`**

In this default (non-PCRE2) build, allocates and returns the exact
unavailability message `pcre2UnavailableMsg` paired with `false`.
Claim: `conditional` on `h_str` (`StringOpsModel` from `ext-rg-alloc`). -/
@[step]
theorem generate_pcre2_spec
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    generate_pcre2 ⦃ (out : String) (avail : Bool) =>
      out = pcre2UnavailableMsg ∧ avail = false ⦄ := by
  sorry

end rg.flags.doc.version
