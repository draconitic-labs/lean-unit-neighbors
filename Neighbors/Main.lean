import Neighbors.Fields
import Neighbors.Transfer
import Submission.Geometry.Counterexamples.UnitDistance

/-!
# From the split extension to configurations in every size
-/

noncomputable section
namespace Neighbors

open Filter Submission Submission.TBluepr Submission.TBluepr.STBuild

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

/-- Use the infinite extension itself, and choose a new chain of subfields. -/
theorem exact_tower :
    ∃ T : SplitTotallyTower.{0}, ∀ j : ℕ, Module.finrank ℚ (T.fields j) = 3 ^ j := by
  refine fixed_layers cutField cut_group_prothree initialRamifiedPrimes ramified_primes_prime
    (by decide) ?ram splitPrimeSet split_set_infinite ?split
  case split =>
    intro q hq
    refine ⟨?_, split_set_four hq, split_splits_cut hq⟩
    obtain ⟨i,rfl⟩ := hq
    exact chosenPrime_prime i
  case ram =>
    intro K _ _ _ _ h
    exact unramified_outside_embeds (STBuild.embeds_extension_trans h cut_embeds_pro)

/-- The finite-level estimates apply to every split totally real tower. -/
theorem configurations : ∃ A B : ℝ, 1 < A ∧ A < B ∧ Levels A B := by
  obtain ⟨T,deg⟩ := exact_tower
  obtain ⟨data,levels⟩ := point_sets_tower T
  refine ⟨data.A,data.B,data.hA_gt,data.hBA,?_⟩
  intro j
  obtain ⟨P,_,hs,he⟩ := levels j
  rw [deg] at hs he
  refine ⟨P,hs,?_⟩
  rw [total_eq]
  exact he

end Neighbors

namespace Erdos92

open Filter Neighbors

/-- For each sufficiently large n we can insist on the *same* radius 1
at all n points. -/
theorem all_sizes :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∃ P, Rich P ((n : ℝ) ^ e) ∧ P.card = n := by
  obtain ⟨A,B,ha,hb,h⟩ := configurations
  exact uniform_power ha hb h

theorem polynomial_lower_bound :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ e ≤ (f n : ℝ) := by
  obtain ⟨e,he,h⟩ := all_sizes
  refine ⟨e,he,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨P,hP,rfl⟩ := hn
  exact rich_le hP

theorem erdos_92.variants.weak :
    ¬ ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n^(o n) :=
  PowerBound.weak polynomial_lower_bound

theorem erdos_92.variants.strong :
    ¬ ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n^(c / (n : ℝ).log.log) :=
  PowerBound.strong polynomial_lower_bound

end Erdos92
