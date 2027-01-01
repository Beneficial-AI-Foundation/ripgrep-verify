import Proofs.GrepRegex.Error

open Aeneas Aeneas.Std Result

namespace grep_regex.error

recall Error.kind_spec (self : error.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) => result = self.kind ⦄

end grep_regex.error
