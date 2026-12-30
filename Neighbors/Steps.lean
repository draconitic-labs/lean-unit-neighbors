import Mathlib.GroupTheory.Sylow
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Open normal subgroups in steps of a prime
-/

noncomputable section
namespace Neighbors

open Subgroup

section FiniteGroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Every nontrivial normal subgroup of a finite p-group has a central subgroup of order p. -/
theorem central_slice (hp : IsPGroup p G) (K : Subgroup G) [K.Normal] (hne : K ≠ ⊥) :
    ∃ S : Subgroup G, S ≤ K ∧ S.Normal ∧ Nat.card S = p := by
  have hk := K.one_lt_card_iff_ne_bot.mpr hne
  have hd : p ∣ Nat.card K :=
    (hp.to_subgroup K).card_eq_or_dvd.resolve_left (ne_of_gt hk)
  have hfix : (1 : K) ∈ MulAction.fixedPoints (ConjAct G) K := fun g => smul_one g
  obtain ⟨b, hb, hb'⟩ :=
    (hp.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd hfix
  have hbc : (b : G) ∈ center G := by
    change (b : G) ∈ (↑(center G) : Set G)
    rw [← ConjAct.fixedPoints_eq_center]
    exact fun g => congrArg Subtype.val (hb g)
  let C := K ⊓ center G
  have hc : C ≠ ⊥ := by
    intro h
    have hmem : (b : G) ∈ C := ⟨b.property, hbc⟩
    rw [h, mem_bot] at hmem
    exact hb' (Subtype.ext hmem.symm)
  have hpos : 1 < Nat.card C := C.one_lt_card_iff_ne_bot.mpr hc
  have hcdiv := (hp.to_subgroup C).card_eq_or_dvd.resolve_left (ne_of_gt hpos)
  have hcard : p ^ 1 ≤ Nat.card C := by
    rw [pow_one]
    exact Nat.le_of_dvd (by omega) hcdiv
  obtain ⟨S,hS,hpS⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card Fact.out hp hcard
  refine ⟨S, hS.trans inf_le_left, ?_, by simpa using hpS⟩
  constructor
  intro x hx y
  rw [mem_center_iff.mp (hS hx).2 y, mul_inv_cancel_right]
  exact hx

end FiniteGroup

section Profinite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} [hp : Fact p.Prime]

/-- Pick a proper refinement of least index. In the corresponding finite quotient, a
central order-p subgroup in the image of the original subgroup must exhaust that image. -/
theorem prime_step (hP : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hu : ∀ n : ℕ, ∃ U : OpenNormalSubgroup G, n ≤ (U : Subgroup G).index)
    (H : OpenNormalSubgroup G) :
    ∃ N : OpenNormalSubgroup G, N ≤ H ∧
      (N : Subgroup G).index = (H : Subgroup G).index * p := by
  classical
  let pred := fun n => ∃ U : OpenNormalSubgroup G, U < H ∧ (U : Subgroup G).index = n
  have hex : ∃ n, pred n := by
    obtain ⟨U,hu'⟩ := hu ((H : Subgroup G).index + 1)
    have hn : ¬ H ≤ U := by
      intro h
      haveI : Finite (G ⧸ (H : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ H.isOpen'
      haveI : (H : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have hi := Subgroup.index_antitone (show (H : Subgroup G) ≤ U from h)
      omega
    exact ⟨_, H ⊓ U, ⟨inf_le_left, fun h => hn (h.trans inf_le_right)⟩, rfl⟩
  obtain ⟨N,hNH,hidx⟩ := Nat.find_spec hex
  let q : G →* (G ⧸ (N : Subgroup G)) := QuotientGroup.mk' (N : Subgroup G)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = (N : Subgroup G) := QuotientGroup.ker_mk' _
  let K := (H : Subgroup G).map q
  haveI : K.Normal := Subgroup.Normal.map (inferInstance : (H : Subgroup G).Normal) q hq
  have hK : K.comap q = (H : Subgroup G) := by
    exact Subgroup.comap_map_eq_self (ker.le.trans hNH.le)
  have hne : K ≠ ⊥ := by
    intro h
    rw [h, MonoidHom.comap_bot, ker] at hK
    exact hNH.not_ge (show (H : Subgroup G) ≤ N from hK.ge)
  obtain ⟨S,hSK,hSn,hcard⟩ := central_slice (hP N) K hne
  have hNS : (N : Subgroup G) ≤ S.comap q := ker.ge.trans (S.ker_le_comap q)
  let M : OpenNormalSubgroup G :=
    { toSubgroup := S.comap q
      isOpen' := Subgroup.isOpen_mono hNS N.isOpen'
      isNormal' := hSn.comap q }
  have hMH : M ≤ H := (Subgroup.comap_mono hSK).trans hK.le
  have hcount : (M : Subgroup G).index * p = (N : Subgroup G).index := by
    change (S.comap q).index * p = (N : Subgroup G).index
    rw [Subgroup.index_comap_of_surjective _ hq, ← hcard, S.index_mul_card,
      Subgroup.index_eq_card]
  have heq : M = H := by
    by_contra h
    have hmin := Nat.find_min' hex (show pred (M : Subgroup G).index from
      ⟨M,lt_of_le_of_ne hMH h,rfl⟩)
    haveI : Finite (G ⧸ (M : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ M.isOpen'
    have hpos : 0 < (M : Subgroup G).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hgt := Nat.mul_lt_mul_of_pos_left hp.out.one_lt hpos
    rw [Nat.mul_one] at hgt
    omega
  exact ⟨N,hNH.le, by rw [← heq, hcount]⟩

/-- Interpolate a chain with no missing powers of p. -/
theorem uniform_chain (hP : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hu : ∀ n : ℕ, ∃ U : OpenNormalSubgroup G, n ≤ (U : Subgroup G).index) :
    ∃ U : ℕ → OpenNormalSubgroup G, (∀ j, U (j+1) ≤ U j) ∧
      ∀ j, (U j : Subgroup G).index = p ^ j := by
  choose next hn he using prime_step hP hu
  let U₀ : OpenNormalSubgroup G := { toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }
  let U := fun j => Nat.rec (motive := fun _ => OpenNormalSubgroup G) U₀ (fun _ H => next H) j
  refine ⟨U,fun j => hn (U j),?_⟩
  intro j
  induction j with
  | zero =>
    change (⊤ : Subgroup G).index = p ^ 0
    simp
  | succ j ih =>
    exact (he (U j)).trans (by rw [ih,pow_succ])

end Profinite

end Neighbors
