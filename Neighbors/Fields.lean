import Neighbors.Steps
import Submission.FieldTheory.SplitRealTower
import Submission.FieldTheory.Blueprint
import Submission.Topology.OpenNormal

/-!
# A split totally real tower with exact degrees
-/

noncomputable section
namespace Neighbors

open Filter NumberField Submission Submission.TBluepr

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- An infinite pro-3 Galois extension with a fixed tame ramification set and
infinitely many completely split primes congruent to 1 modulo 4 supplies
a tower with degree exactly 3^j at level j. -/
private theorem fixed_layers_canonical (L : Type) [Field L] [CharZero L] [IsGalois ℚ L]
    (hp : InfiniteProGroup Gal(L/ℚ)) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) (h3 : 3 ∉ S)
    (hr : ∀ (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K],
      EmbedsIntoExtension K L → UnramifiedOutside K S)
    (P : Set ℕ) (hi : P.Infinite)
    (hs : ∀ q ∈ P, Nat.Prime q ∧ q % 4 = 1 ∧ SplitsCompletelyExtension q L) :
    ∃ T : SplitTotallyTower.{0}, ∀ j : ℕ, Module.finrank ℚ (T.fields j) = 3 ^ j := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Infinite Gal(L/ℚ) := hp.1
  obtain ⟨U,hchain,hidx⟩ := uniform_chain hp.2 (open_normal_index (Γ := Gal(L/ℚ)))
  let F (j : ℕ) := IntermediateField.fixedField (U j : Subgroup Gal(L/ℚ))
  let C (j : ℕ) : ClosedSubgroup Gal(L/ℚ) :=
    { toSubgroup := U j, isClosed' := (U j).toOpenSubgroup.isClosed }
  have fix (j) : (F j).fixingSubgroup = (U j : Subgroup Gal(L/ℚ)) :=
    InfiniteGalois.fixingSubgroup_fixedField (C j)
  have fg (j) : FiniteDimensional ℚ (F j) ∧ IsGalois ℚ (F j) := by
    apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (F j)).mp
    rw [fix]
    exact ⟨(U j).isOpen', (U j).isNormal'⟩
  have deg (j) : Module.finrank ℚ (F j) = 3 ^ j := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, fix, hidx]
  letI nf (j) : NumberField (F j) := by
    letI := (fg j).1
    exact NumberField.of_module_finite ℚ _
  letI gal (j) : IsGalois ℚ (F j) := (fg j).2
  have pg (j) : IsPGroup 3 (Gal(F j/ℚ)) := by
    letI : (C j).toSubgroup.Normal := (U j).isNormal'
    exact (hp.2 (U j)).of_equiv (galoisFixedField (C j))
  have emb (j) : EmbedsIntoExtension (F j) L := ⟨(F j).val⟩
  have incl (j) : F j ↪ F (j+1) := by
    let f : F j →ₐ[ℚ] F (j+1) := IntermediateField.inclusion
      (IntermediateField.fixedField_antitone (hchain j))
    exact ⟨f, f.injective⟩
  have ht : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop := by
    simp_rw [deg]
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hd (j) : rootDiscriminant (F j) ≤ ∏ q ∈ S, (q : ℝ) :=
    discriminant_ramified_ell 3 Nat.prime_three (F j) (pg j) S hS h3 (hr (F j) (emb j))
  let T : SplitTotallyTower.{0} :=
    { fields := fun j => ↥(F j)
      instField := fun _ => inferInstance
      instNumberField := nf
      inclusions := incl
      totallyReal := fun j => totally_gal_rat Nat.prime_three (by decide) (F j) (pg j)
      degree_tendsto_top := ht
      rootDiscriminant_bounded := ⟨_,hd⟩
      splitPrimes := P
      splitPrimes_infinite := hi
      splitPrimes_spec := fun {q} hq =>
        ⟨(hs q hq).1,(hs q hq).2.1,fun j => (hs q hq).2.2 (F j) (emb j) (gal j)⟩ }
  exact ⟨T,deg⟩

/-- Apply the construction with any given rational algebra structure on the ambient field. -/
theorem fixed_layers (L : Type) [Field L] [CharZero L] [a : Algebra ℚ L] [IsGalois ℚ L]
    (hp : InfiniteProGroup Gal(L/ℚ)) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) (h3 : 3 ∉ S)
    (hr : ∀ (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K],
      EmbedsIntoExtension K L → UnramifiedOutside K S)
    (P : Set ℕ) (hi : P.Infinite)
    (hs : ∀ q ∈ P, Nat.Prime q ∧ q % 4 = 1 ∧ SplitsCompletelyExtension q L) :
    ∃ T : SplitTotallyTower.{0}, ∀ j : ℕ, Module.finrank ℚ (T.fields j) = 3 ^ j := by
  have e : a = (DivisionRing.toRatAlgebra : Algebra ℚ L) := Subsingleton.elim _ _
  subst a
  exact fixed_layers_canonical L hp S hS h3 hr P hi hs

end Neighbors
