import Lollipop.Lemma_8_4.Proof

/-!
Manuscript Lemma 8.4 (`lem:blowup`): every admissible four-cluster size vector
has a generic realization with the Karlsson lower crossing polynomial.
-/

namespace Lollipop.Manuscript.Lemma_8_4

open Concrete Concrete.EndToEnd Concrete.EndToEnd.Lower

abbrev Statement {n : Nat} (q : QuadVec n) : Prop :=
  q ∈ quadVecs n ->
    exists A : Arrangement n,
      IsGeneric A /\
      ((totalCrossingsNat A : Nat) : Rat) = lowerCrossingsOfQuad q

theorem holds {n : Nat} (q : QuadVec n) : Statement q := proof q

end Lollipop.Manuscript.Lemma_8_4
