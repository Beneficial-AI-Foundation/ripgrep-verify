import Proofs.Ignore.Lib

open Aeneas Aeneas.Std Result
open ignore
open Specs.Defs.Ignore

namespace ignore

recall Error.is_partial_spec (self : IgnoreError) :
    Error.is_partial self ⦃ (result : Bool) =>
      result = errorIsPartial self ⦄

recall Error.is_io_spec (self : IgnoreError) :
    Error.is_io self ⦃ (result : Bool) =>
      result = errorIsIo self ⦄

recall Error.io_error_spec (self : IgnoreError) :
    Error.io_error self ⦃ (result : Option IoError) =>
      result = errorIoError self ⦄

recall Error.into_io_error_spec (self : IgnoreError)
    (h_rem : VecRemoveSingletonClause) :
    Error.into_io_error self ⦃ (result : Option IoError) =>
      result = errorIoError self ⦄

recall Error.depth_spec (self : IgnoreError) :
    Error.depth self ⦃ (result : Option Usize) =>
      result = errorDepth self ⦄

recall Error.from_io_error_spec (err : IoError) :
    errFromIo err ⦃ (result : IgnoreError) =>
      result = .Io err ⦄

recall Match.is_none_spec {T : Type _} (self : Match T) :
    Match.is_none self ⦃ (result : Bool) =>
      result = matchIsNone self ⦄

recall Match.is_ignore_spec {T : Type _} (self : Match T) :
    Match.is_ignore self ⦃ (result : Bool) =>
      result = matchIsIgnore self ⦄

recall Match.is_whitelist_spec {T : Type _} (self : Match T) :
    Match.is_whitelist self ⦃ (result : Bool) =>
      result = matchIsWhitelist self ⦄

recall Match.invert_spec {T : Type _} (self : Match T) :
    Match.invert self ⦃ (result : Match T) =>
      result = matchInvert self ⦄

recall Match.inner_spec {T : Type _} (self : Match T) :
    Match.inner self ⦃ (result : Option T) =>
      result = matchInner self ⦄

recall Match.map_spec {T U F : Type _} (fnInst : FnOnceTy F T U)
    (self : Match T) (f : F)
    (h_f : match self with
      | .None => True
      | .Ignore t | .Whitelist t =>
        ∃ u : U, fnInst.call_once f t ⦃ (r : U) => r = u ⦄) :
    Match.map fnInst self f ⦃ (result : Match U) =>
      match self with
      | .None => result = .None
      | .Ignore t => ∃ u, fnInst.call_once f t ⦃ (r : U) => r = u ⦄ ∧ result = .Ignore u
      | .Whitelist t =>
        ∃ u, fnInst.call_once f t ⦃ (r : U) => r = u ⦄ ∧ result = .Whitelist u ⦄

recall Match.or_spec {T : Type _} (self other : Match T) :
    Match.or self other ⦃ (result : Match T) =>
      result = matchOr self other ⦄

end ignore
