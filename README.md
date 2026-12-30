# Erdős Problem #1172 — Independent Lean 4 Formalization (Parts 1–3 & Finite-Palette Omission)

Self-contained Lean 4 (`v4.37.1` + Mathlib) formalization covering all three displayed partition-calculus statements of Erdős Problem #1172 under GCH, together with finite-palette omission theorems and structural obstructions toward the remaining open infinite-colour question $\omega_3 \to (\omega_2 + 2)^2_\omega$.

## Verified Scope (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

All theorems compile cleanly against `leanprover/lean4:v4.37.1` and Mathlib with only `[propext, Classical.choice, Quot.sound]`:

1. **Part 1 (`Erdos1172.OrdinalPartition`):**
   - `Erdos1172.erdos_1172.part1 : GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2)`
   - General Erdős–Rado stepping-up theorem `(2^κ)⁺ → (κ⁺ + 1)²_κ` for every infinite cardinal `κ` without GCH (`OrdinalPartition.erdos_rado`).
2. **Part 2 (`Erdos1172.ExactDeclarationCoverage`, `Erdos1172.OrdinalExtensionTheorem`):**
   - `Erdos1172.erdos_1172.part2 : GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω)`
3. **Part 3 — Two Independent Formal Proofs:**
   - `Erdos1172.BHTBaseRelation`: `Erdos1172.erdos_1172.part3 : GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2)` via `BHTTreeCalculus` fusion without forcing.
   - `Erdos1172.BHTOrdinalAssembly`: independent proof `BHT.part3` via stationary block extraction (`BHTBlocks`, `BHTStationary`, `BHTExtraction`).
4. **Finite-Palette Omission & Obstructions (`BHTFiniteColours`, `TwoColourOmission`, `ManyTopReflection`, `EndpointObstruction`, `StationaryPatternObstruction`):**
   - Formalized `finite_omission`, `omega_three_arrow3`, `omega_three_finite` (all finite palettes in Lean without forcing), plus structural countermodels and reflection lemmas clarifying the remaining gap for $\omega$ colours.

## Attribution & Honesty

- **Status:** `PARTIAL` with respect to the full Erdős #1172 page, because the fourth question mentioned in the literature ($\omega_3 \to (\omega_2 + 2)^2_\omega$ under GCH, Baumgartner–Hajnal–Todorčević 1993) remains open.
- **Prior Art:** Parts 1–3 formalize classical results of Erdős–Rado (1956) and Baumgartner–Hajnal–Todorčević (1993, Theorem 4.1). Independent Lean 4 formalizations of Parts 1–3 were also published earlier by other authors (`tokengr1nder/Erdos1172`, `palmentropyc/erdos-1172`, and Seijo's proof notes); all Lean code in this repository was written independently from Mathlib without copying unlicensed external source files.

## Verification

```bash
lake build
```
