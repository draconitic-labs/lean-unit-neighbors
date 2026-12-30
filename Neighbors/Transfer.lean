/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Neighbors.Scale

/-!
# Equal distances in the Euclidean plane

The four definitions following `Plane` are adapted from the Formal Conjectures authors'
`FormalConjectures/ErdosProblems/92.lean`. Here the plane has a local abbreviation.
The estimates and proofs are separate from the source file.
-/

noncomputable section
open Finset Filter Topology Neighbors
open scoped Classical

namespace Erdos92

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def maxEquidistantPointsAt (x : Plane) (points : Finset Plane) : ℕ :=
  letI otherPoints := points.erase x
  letI distances := otherPoints.image (dist x)
  sSup (distances.image fun d ↦ (otherPoints.filter fun p ↦ dist x p = d).card)

def hasMinEquidistantProperty (k : ℕ) (A : Finset Plane) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, k ≤ maxEquidistantPointsAt x A

noncomputable def possible_f_values (n : ℕ) : Set ℕ :=
  {k | ∃ (points : Finset Plane) (_ : points.card = n), hasMinEquidistantProperty k points}

noncomputable def f (n : ℕ) : ℕ := sSup <| possible_f_values n

theorem possible_f_values_BddAbove (n : ℕ) : BddAbove (possible_f_values n) := by
  refine ⟨n, ?_⟩
  rintro k ⟨P,rfl,⟨z,hz⟩,hk⟩
  apply (hk z hz).trans
  unfold maxEquidistantPointsAt
  apply csSup_le'
  intro a ha
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  exact (card_filter_le _ _).trans card_erase_le

private def plane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- One circle of radius one is already enough. -/
private lemma hits_le_max (P : Finset ℂ) (x : ℂ) :
    (hits P x).card ≤ maxEquidistantPointsAt (plane x) (P.image plane) := by
  let Q := (P.image plane).erase (plane x)
  have hsub : (hits P x).image plane ⊆ Q.filter (fun y => dist (plane x) y = 1) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    have he : y ≠ x := by rintro rfl; simp at hd
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨plane.injective.ne he,mem_image_of_mem _ hy⟩,
      by simpa only [plane.dist_map] using hd⟩
  by_cases hp : (hits P x).Nonempty
  · have h1 : 1 ∈ Q.image (dist (plane x)) := by
      obtain ⟨z,hz⟩ := (hp.image plane).mono hsub
      exact mem_image.mpr ⟨z,mem_filter.mp hz⟩
    rw [← card_image_of_injective _ plane.injective]
    refine (card_le_card hsub).trans ?_
    let s := (Q.image (dist (plane x))).image
      (fun d => (Q.filter fun y => dist (plane x) y = d).card)
    change _ ≤ sSup (s : Set ℕ)
    apply le_csSup s.finite_toSet.bddAbove
    exact mem_image.mpr ⟨1,h1,rfl⟩
  · simp [not_nonempty_iff_eq_empty.mp hp]

theorem rich_le {P : Finset ℂ} {d : ℝ} (hp : Rich P d) :
    d ≤ (f P.card : ℝ) := by
  apply (Nat.le_ceil d).trans
  apply Nat.cast_le.mpr
  apply le_csSup (possible_f_values_BddAbove _)
  refine ⟨P.image plane,card_image_of_injective _ plane.injective,hp.1.image _,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (Nat.ceil_le.mpr (hp.2 x hx)).trans (hits_le_max P x)

def PowerBound : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ e ≤ (f n : ℝ)

/-- An eventual power lower bound excludes even an eventual upper bound with vanishing exponent. -/
theorem PowerBound.excludes (h : PowerBound) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ¬ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ n ^ (u n) := by
  obtain ⟨e,he,hlo⟩ := h
  intro hhi
  obtain ⟨n,a,b,c,d⟩ := (hlo.and (hhi.and ((hu.eventually (gt_mem_nhds he)).and
    (eventually_gt_atTop 1)))).exists
  exact (Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < n by exact_mod_cast d)
    (show u n < e from c)).not_ge (a.trans b)

theorem PowerBound.weak (h : PowerBound) :
    ¬ ∃ u : ℕ → ℝ, u =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n^(u n) := by
  rintro ⟨u,hu,hb⟩
  apply h.excludes ((Asymptotics.isLittleO_one_iff ℝ).mp hu)
  exact Eventually.of_forall hb

theorem PowerBound.strong (h : PowerBound) :
    ¬ ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n^(c / (n : ℝ).log.log) := by
  rintro ⟨c,_,hc⟩
  refine h.excludes (u := fun n => c / (n : ℝ).log.log) ?_ hc
  have ht := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_const_nhds.div_atTop ht

end Erdos92
