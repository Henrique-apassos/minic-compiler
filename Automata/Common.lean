-- ─────────────────────────────────────────────
-- Common.lean
-- Tipos base compartilhados por Thompson, Subset,
-- Minimize e pelo scanner.
-- ─────────────────────────────────────────────

abbrev State      := Nat
abbrev Symbol     := String
abbrev Transition := (State × Symbol) × State
