import FormLang.Stage2.ProofInboxClosure

/-! Public hosted input boundary. `ProofInbox.load obs path` reads a raw
`.form` root and answers `ProofImports.run` batches until failure or a
complete root-first list. `load_iff` and `load_none_iff` characterize both
outcomes. `load_resolve`, `load_observed` and `load_directory` give the
resolver result and the exact descriptor and stable-directory interpretations.
`load_complete` identifies every sibling with an entry in the DFS postorder.
`load_world` identifies this set with exact reachability in the directory.
See `ProofInboxRead` and `ProofInboxLoop` for the path and execution model. -/
