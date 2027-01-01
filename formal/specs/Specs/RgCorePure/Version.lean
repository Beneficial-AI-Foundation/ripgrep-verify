import Proofs.RgCorePure.Version

/-!
# Public Spec Recalls for `rg::flags::doc::version`

Six `format!`-dependent version functions (`generate_digits`, `generate_short`,
`features`, `compile_cpu_features`, `runtime_cpu_features`, `generate_long`)
are deferred due to Aeneas `core::fmt::Arguments → Unit` erasure.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.doc.version
open Specs.Utf8 Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Version

recall sign_spec (enabled : Bool) :
    sign enabled ⦃ (result : Str) =>
      result = if enabled then toStr "+" else toStr "-" ⦄

recall join_comma_spec (xs : Slice String)
    (h_elem : ∀ s ∈ xs.val, StringFitsUsize s)
    (h_out : StringGrowFitsIsize (joinCommaModel xs.val))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    join_comma xs ⦃ (result : String) =>
      result = joinCommaModel xs.val ⦄

recall generate_pcre2_spec
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    generate_pcre2 ⦃ (out : String) (avail : Bool) =>
      out = pcre2UnavailableMsg ∧ avail = false ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'rg.flags.doc.version.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sign_spec

/--
info: 'rg.flags.doc.version.join_comma_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.Insts.CoreConvertFromShared0Str.from,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms join_comma_spec

/--
info: 'rg.flags.doc.version.generate_pcre2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.Insts.CoreConvertFromShared0Str.from,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms generate_pcre2_spec

-- === End axiom guards ===

end Specs.RgCorePure.Version
