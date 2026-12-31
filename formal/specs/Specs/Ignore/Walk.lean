import Proofs.Ignore.Walk

open Aeneas Aeneas.Std Result
open ignore ignore.walk ignore.overrides ignore.types ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.walk

recall DirEntry.path_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.path self ⦃ (_ : FsPath) => True ⦄

recall DirEntry.into_path_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.into_path self ⦃ (_ : FsPathBuf) => True ⦄

recall DirEntry.path_is_symlink_spec (self : DirEntry)
    (h_ext : IgnoreExtContract) :
    DirEntry.path_is_symlink self ⦃ (result : Bool) =>
      match self.dent with
      | .Stdin => result = false
      | _ => True ⦄

recall DirEntry.is_stdin_spec (self : DirEntry) :
    DirEntry.is_stdin self ⦃ (result : Bool) =>
      match self.dent with
      | .Stdin => result = true
      | .Walkdir _ | .Raw _ => result = false ⦄

recall DirEntry.metadata_spec (self : DirEntry)
    (h_lib : IgnoreLibOpaqueContract) (h_ext : IgnoreExtContract) :
    DirEntry.metadata self
      ⦃ (_ : core.result.Result FsMetadata IgnoreError) => True ⦄

recall DirEntry.file_type_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.file_type self ⦃ (result : Option FsFileType) =>
      match self.dent with
      | .Stdin => result = none
      | _ => True ⦄

recall DirEntry.file_name_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.file_name self ⦃ (_ : OsStrTy) => True ⦄

recall DirEntry.depth_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.depth self ⦃ (result : Usize) =>
      match self.dent with
      | .Stdin => result = 0#usize
      | .Raw r => result = r.depth
      | .Walkdir _ => True ⦄

recall DirEntry.ino_spec (self : DirEntry) (h_ext : IgnoreExtContract) :
    DirEntry.ino self ⦃ (result : Option U64) =>
      match self.dent with
      | .Stdin => result = none
      | .Raw r => result = some r.ino
      | .Walkdir _ => True ⦄

recall DirEntry.error_spec (self : DirEntry) :
    DirEntry.error self ⦃ (result : Option IgnoreError) =>
      result = self.err ⦄

recall DirEntry.new_stdin_spec :
    DirEntry.new_stdin ⦃ (result : DirEntry) =>
      result = { dent := .Stdin, err := none } ⦄

recall WalkBuilder.empty_spec
    (h_dir : IgnoreDirOpaqueContract) (h_gi : IgnoreGitignoreOpaqueContract)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    WalkBuilder.empty ⦃ (result : WalkBuilder) =>
      result.paths.val = [] ∧
      result.max_depth = none ∧
      result.min_depth = none ∧
      result.follow_links = false ∧
      result.same_file_system = false ∧
      result.threads = 0#usize ⦄

recall WalkBuilder.new_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
    (h_asref : asRefPathOk asRefInst path)
    (h_dir : IgnoreDirOpaqueContract) (h_gi : IgnoreGitignoreOpaqueContract)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    WalkBuilder.new asRefInst path ⦃ (result : WalkBuilder) =>
      vecLen result.paths = 1 ⦄

recall WalkBuilder.from_iter_spec {P I It : Type _}
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It) (paths : I)
    (h_iter : intoIterInst.into_iter paths ⦃ (_ : It) => True ⦄)
    (h_dir : IgnoreDirOpaqueContract) (h_gi : IgnoreGitignoreOpaqueContract)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    WalkBuilder.from_iter asRefInst intoIterInst paths
      ⦃ (_ : WalkBuilder) => True ⦄

recall WalkBuilder.build_spec (self : WalkBuilder)
    (h_walk : IgnoreWalkOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.build self ⦃ (_ : Walk) => True ⦄

recall WalkBuilder.build_matchers_spec (self : WalkBuilder)
    (h_inc : IgnoreIncrementalOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.build_matchers self
      ⦃ (result : alloc.vec.Vec IncrementalIgnore) =>
        vecLen result = vecLen self.paths ⦄

recall WalkBuilder.build_parallel_spec (self : WalkBuilder)
    (h_walk : IgnoreWalkOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.build_parallel self ⦃ (_ : WalkParallelTy) => True ⦄

recall WalkBuilder.add_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : WalkBuilder) (path : P)
    (h_asref : asRefPathOk asRefInst path) (h_ext : IgnoreExtContract)
    (h_cap : vecLen self.paths < Usize.max) :
    WalkBuilder.add asRefInst self path
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        vecLen res.paths = vecLen self.paths + 1 ∧ back = id ⦄

recall WalkBuilder.max_depth_spec (self : WalkBuilder) (depth : Option Usize) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res = { self with max_depth := clampMaxDepth self.min_depth depth } ∧
        back = id ⦄

recall WalkBuilder.min_depth_spec (self : WalkBuilder) (depth : Option Usize) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res = { self with min_depth := clampMinDepth self.max_depth depth } ∧
        back = id ⦄

recall WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.follow_links = yes ∧
        (wbOpts res).follow_links = yes ∧
        back = id ⦄

recall WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res = { self with max_filesize := filesize } ∧ back = id ⦄

recall WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res = { self with threads := n } ∧ back = id ⦄

recall WalkBuilder.add_ignore_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : WalkBuilder) (path : P) (h_asref : asRefPathOk asRefInst path)
    (h_lib : IgnoreLibOpaqueContract) (h_gi : IgnoreGitignoreOpaqueContract)
    (h_walk : IgnoreWalkOpaqueContract) (h_ext : IgnoreExtContract) :
    WalkBuilder.add_ignore asRefInst self path
      ⦃ (_ : Option IgnoreError) (_ : WalkBuilder) => True ⦄

recall WalkBuilder.add_custom_ignore_filename_spec {S : Type _}
    (asRefInst : AsRef S OsStrTy) (self : WalkBuilder) (file_name : S)
    (h_asref : asRefOsStrOk asRefInst file_name) (h_ext : IgnoreExtContract) :
    WalkBuilder.add_custom_ignore_filename asRefInst self file_name
      ⦃ (_ : WalkBuilder) (back : WalkBuilder → WalkBuilder) => back = id ⦄

recall WalkBuilder.overrides_spec (self : WalkBuilder) (ov : Override)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.overrides self ov
      ⦃ (_ : WalkBuilder) (back : WalkBuilder → WalkBuilder) => back = id ⦄

recall WalkBuilder.types_spec (self : WalkBuilder) (ty : Types)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.types self ty
      ⦃ (_ : WalkBuilder) (back : WalkBuilder → WalkBuilder) => back = id ⦄

recall WalkBuilder.standard_filters_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.standard_filters self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = withStandardFilters self.ig_builder.opts yes ∧
        back = id ⦄

recall WalkBuilder.hidden_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.hidden self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with hidden := yes } ∧
        back = id ⦄

recall WalkBuilder.parents_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.parents self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with parents := yes } ∧
        back = id ⦄

recall WalkBuilder.ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with ignore := yes } ∧
        back = id ⦄

recall WalkBuilder.git_global_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_global self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with git_global := yes } ∧
        back = id ⦄

recall WalkBuilder.git_ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with git_ignore := yes } ∧
        back = id ⦄

recall WalkBuilder.git_exclude_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_exclude self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with git_exclude := yes } ∧
        back = id ⦄

recall WalkBuilder.require_git_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.require_git self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts = { self.ig_builder.opts with require_git := yes } ∧
        back = id ⦄

recall WalkBuilder.ignore_case_insensitive_spec
    (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore_case_insensitive self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.ig_builder.opts =
          { self.ig_builder.opts with ignore_case_insensitive := yes } ∧
        back = id ⦄

recall WalkBuilder.sort_by_file_path_spec {F : Type _}
    (fnInst : FnTy F (FsPath × FsPath) Ordering) (self : WalkBuilder) (cmp : F)
    (h_sorter : walk.dyn_cbs.sorter_by_path fnInst cmp ⦃ (_ : SorterTy) => True ⦄) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.sorter.isSome = true ∧ back = id ⦄

recall WalkBuilder.sort_by_file_name_spec {F : Type _}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering) (self : WalkBuilder) (cmp : F)
    (h_sorter : walk.dyn_cbs.sorter_by_name fnInst cmp ⦃ (_ : SorterTy) => True ⦄) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.sorter.isSome = true ∧ back = id ⦄

recall WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res = { self with same_file_system := yes } ∧ back = id ⦄

recall WalkBuilder.skip_stdout_spec (self : WalkBuilder) (yes : Bool)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.skip_stdout self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        (yes = false → res.skip = none) ∧ back = id ⦄

recall WalkBuilder.filter_entry_spec {P : Type _}
    (fnInst : FnTy P DirEntry Bool) (self : WalkBuilder) (pred : P)
    (h_filter : walk.dyn_cbs.new_filter fnInst pred ⦃ (_ : FilterTy) => True ⦄) :
    WalkBuilder.filter_entry fnInst self pred
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.filter.isSome = true ∧ back = id ⦄

recall WalkBuilder.current_dir_spec {T0 : Type _}
    (intoInst : Into T0 FsPathBuf) (self : WalkBuilder) (cwd : T0)
    (h_into : intoInst.into cwd ⦃ (_ : FsPathBuf) => True ⦄)
    (h_ext : IgnoreExtContract) :
    WalkBuilder.current_dir intoInst self cwd
      ⦃ (_ : WalkBuilder) (back : WalkBuilder → WalkBuilder) => back = id ⦄

recall Walk.new_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
    (h_asref : asRefPathOk asRefInst path)
    (h_walk : IgnoreWalkOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    Walk.new asRefInst path ⦃ (_ : Walk) => True ⦄

recall Walk.from_iter_spec {P I It : Type _}
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It) (paths : I)
    (h_iter : intoIterInst.into_iter paths ⦃ (_ : It) => True ⦄)
    (h_walk : IgnoreWalkOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    Walk.from_iter asRefInst intoIterInst paths ⦃ (_ : Walk) => True ⦄

recall Walk.next_spec (self : Walk)
    (h_walk : IgnoreWalkOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_lib : IgnoreLibOpaqueContract) (h_ext : IgnoreExtContract) :
    walkNext self
      ⦃ (_ : Option (core.result.Result DirEntry IgnoreError)) (_ : Walk) =>
        True ⦄

end ignore.walk
