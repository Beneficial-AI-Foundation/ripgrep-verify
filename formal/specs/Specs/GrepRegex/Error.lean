import Proofs.GrepRegex.Error

open Aeneas Aeneas.Std Result

namespace grep_regex.error

recall Error.kind_spec (self : error.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) => result = self.kind ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_regex.error.Error.kind_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Error.kind_spec

-- === End axiom guards ===

end grep_regex.error
