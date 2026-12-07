/-
Copyright (c) 2025 LARA, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LARA, EPFL
-/
import JordanCurveTheorem.SectionF_IntArith

/-!
# Section G: Set-Theoretic Topology
## HOL Light: Section G (Lines 12022–12657)

Homeomorphisms, closures, images, and their interactions.

Most HOL Light results in this section are standard Mathlib facts:
- `IMAGE_INTERS` ↔ `Set.image_iInter₂` (injective case)
- `homeo_closure` ↔ `Homeomorph.image_closure`
- `INJ_IMAGE` / `image_power_inj` ↔ `Function.Injective.image_eq`
- `homeomorphism_inv` ↔ `Homeomorph.symm`
- `inv_comp_left/right` ↔ `Homeomorph.symm_apply_apply` /
  `Homeomorph.apply_symm_apply`
- `image_inv_image` ↔ `Set.preimage_image_eq` + injectivity
- `image_powerset` ↔ `Homeomorph.image_bijective` (Section F)

We formalize only the custom lemmas that depend on definitions from
earlier sections (`cellAdj`, `numClosure`, `IMAGE2`, `Segment`).
-/

open Set Topology
