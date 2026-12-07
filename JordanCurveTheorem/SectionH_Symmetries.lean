/-
Copyright (c) 2025 LARA, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LARA, EPFL
-/
import JordanCurveTheorem.SectionG_SetTopology

/-!
# Section H: Symmetries
## HOL Light: Section H (Lines 12658–14930)

The three reflection symmetries of the cell decomposition: coordinate swap
(`reflA`), horizontal reflection (`reflB`), and vertical reflection (`reflC`).
These allow reducing case analysis by factors of 2–4 throughout the proof.

### Key HOL Light definitions
- `reflA`: (x, y) ↦ (y, x) — swaps horizontal and vertical edges
- `reflB`: (x, y) ↦ (-x - 1, y) — horizontal reflection
- `reflC`: (x, y) ↦ (x, -y - 1) — vertical reflection
-/

open Set
