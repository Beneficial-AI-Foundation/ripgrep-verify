import Proofs.RgCorePure.Version

open Aeneas Aeneas.Std Result
open rg rg.flags.doc.version
open Specs.Defs.RgCorePure

namespace rg.flags.doc.version

recall sign_spec (enabled : Bool) :
    sign enabled ⦃ (result : Str) =>
      result = if enabled then toStr "+" else toStr "-" ⦄

recall join_comma_spec (xs : Slice String) (h_std : RgStdExtContract) :
    join_comma xs ⦃ (result : String) =>
      result = joinCommaModel xs.val ⦄

recall generate_digits_spec (h_std : RgStdExtContract) :
    generate_digits ⦃ (_ : String) => True ⦄

recall generate_short_spec (h_std : RgStdExtContract) :
    generate_short ⦃ (_ : String) => True ⦄

recall features_spec (h_std : RgStdExtContract) :
    features ⦃ (result : alloc.vec.Vec String) =>
      result.val.length = 1 ⦄

recall compile_cpu_features_spec (h_std : RgStdExtContract) :
    compile_cpu_features ⦃ (result : alloc.vec.Vec String) =>
      result.val.length = 1 ⦄

recall runtime_cpu_features_spec (h_std : RgStdExtContract) :
    runtime_cpu_features ⦃ (result : alloc.vec.Vec String) =>
      result.val.length = 1 ⦄

recall generate_pcre2_spec (h_std : RgStdExtContract) :
    generate_pcre2 ⦃ (_ : String) (avail : Bool) => avail = false ⦄

recall generate_long_spec (h_std : RgStdExtContract) :
    generate_long ⦃ (_ : String) => True ⦄

end rg.flags.doc.version
