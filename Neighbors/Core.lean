import Neighbors.Padding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-!
# Turning many unit pairs into a minimum degree bound
-/

noncomputable section
namespace Neighbors

open Finset Filter Topology

open scoped Classical

def total (P : Finset ℂ) : ℕ := ∑ x ∈ P, (hits P x).card

/-- The arithmetic construction counts unordered pairs by division by two. -/
theorem total_eq (P : Finset ℂ) :
    total P = (P.offDiag.filter fun xy => dist xy.1 xy.2 = 1).card := by
  have heq : (P.offDiag.filter fun xy => dist xy.1 xy.2 = 1) =
      ((P ×ˢ P).filter fun xy => dist xy.1 xy.2 = 1) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    constructor
    · exact fun ⟨⟨hx,hy,_⟩,hd⟩ => ⟨⟨hx,hy⟩,hd⟩
    · rintro ⟨⟨hx,hy⟩,hd⟩
      refine ⟨⟨hx,hy,?_⟩,hd⟩
      rintro rfl
      simp at hd
  rw [heq, card_filter, sum_product]
  simp only [total,hits,card_filter]

/-- Deleting a vertex loses precisely twice its degree from the sum. -/
theorem total_erase (P : Finset ℂ) {x : ℂ} (hx : x ∈ P) :
    total (P.erase x) + 2 * (hits P x).card = total P := by
  let w := fun (z t : ℂ) => if dist z t = 1 then 1 else (0 : ℕ)
  have row (z : ℂ) : (hits (P.erase x) z).card + w x z = (hits P z).card := by
    simp only [hits, card_filter, w, dist_comm x z]
    exact sum_erase_add P (fun t => if dist z t = 1 then 1 else 0) hx
  have diag : ∑ z ∈ P.erase x, w x z = (hits P x).card := by
    rw [hits,card_filter]
    have hh := sum_erase_add P (w x) hx
    have hz : w x x = 0 := by simp [w]
    rw [hz,add_zero] at hh
    exact hh
  have hsum := sum_congr (s₁ := P.erase x) rfl (fun z _ => row z)
  rw [sum_add_distrib,diag] at hsum
  unfold total
  rw [two_mul,← add_assoc,hsum]
  exact sum_erase_add P (fun z => (hits P z).card) hx

/-- Maximize the excess over twice the target degree times the order.
This choice gives every vertex the required degree in a single step. -/
theorem rich_core {P : Finset ℂ} {d : ℝ}
    (h : 2 * d * P.card < (total P : ℝ)) :
    ∃ Q ⊆ P, Rich Q d := by
  let excess := fun Q : Finset ℂ => (total Q : ℝ) - 2 * d * Q.card
  have hP := mem_powerset.mpr (Subset.rfl : P ⊆ P)
  obtain ⟨Q,hQ,hmax⟩ := P.powerset.exists_max_image excess ⟨P,hP⟩
  have hs := mem_powerset.mp hQ
  refine ⟨Q,hs,?_,?_⟩
  · have hpos : 0 < excess Q := lt_of_lt_of_le (sub_pos.mpr h) (hmax P hP)
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hpos
    simp [excess,total] at hpos
  · intro x hx
    have he := hmax (Q.erase x) (mem_powerset.mpr ((erase_subset x Q).trans hs))
    have ht : (total (Q.erase x) : ℝ) + 2 * (hits Q x).card = total Q := by
      exact_mod_cast total_erase Q hx
    have hc : ((Q.erase x).card : ℝ) + 1 = Q.card := by
      exact_mod_cast card_erase_add_one hx
    dsimp [excess] at he
    linarith [congrArg (fun t : ℝ => 2*d*t) hc]

end Neighbors
