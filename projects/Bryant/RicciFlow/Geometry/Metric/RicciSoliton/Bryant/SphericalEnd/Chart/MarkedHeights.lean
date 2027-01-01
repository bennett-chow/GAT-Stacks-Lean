/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.TransverseLevel
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Spherical necks from the height of a marked cylinder

The convergence takes place on a full compact spherical collar. The sign of the
limiting axial coordinate determines whether the marking must reverse its real
factor. Translating the outward potential by a constant preserves cofinality.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]

/-- Arbitrarily high full spherical collars transverse to level sets of the given
height. Each collar is an actual diffeomorphism onto its open image. -/
def HasCofinalTransverseSphericalNecks (f : M → ℝ) : Prop :=
  ∀ B : ℝ, ∃ c ≥ B, ∃ (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (l r : ℝ), l < r ∧
    (∀ θ : S, ∀ t ∈ Icc l r, (θ,t) ∈ Φ.source) ∧
    (∀ θ : S, ∀ t ∈ Ioo l r, 0 < deriv (fun s => f (Φ (θ,s))) t) ∧
    (∀ θ : S, f (Φ (θ,l)) < c ∧ c < f (Φ (θ,r)))

theorem HasCofinalTransverseSphericalNecks.sub_const {f : M → ℝ}
    (h : HasCofinalTransverseSphericalNecks f) (k : ℝ) :
    HasCofinalTransverseSphericalNecks (fun x => f x - k) := by
  intro B
  obtain ⟨c,hc,Φ,l,r,hlr,hs,hd,he⟩ := h (B + k)
  refine ⟨c-k,by linarith,Φ,l,r,hlr,hs,?_,fun θ => ?_⟩
  · intro θ t ht
    simpa only [deriv_sub_const] using hd θ t ht
  · exact ⟨sub_lt_sub_right (he θ).1 _, sub_lt_sub_right (he θ).2 _⟩

private def reverseAxialMarking : (S × ℝ) ≃ₘ⟮P, P⟯ (S × ℝ) :=
  (Diffeomorph.refl (𝓡 3) S ∞).prodCongr
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv.toDiffeomorph

/-- Uniform convergence of centered heights and axial derivatives on an entire
marked unit-width collar produces cofinal spherical levels in either orientation. -/
theorem cofinalTransverseSphericalNecks_of_uniform_height {ι : Type*} {L : Filter ι} [NeBot L]
    (f : M → ℝ) (Φ : ι → PartialDiffeomorph P I₄ (S × ℝ) M ∞) (m d : ι → ℝ)
    (hm : Tendsto m L atTop) (hd : ∀ᶠ i in L, 0 < d i)
    (hsrc : ∀ᶠ i in L, ∀ θ : S, ∀ t ∈ Icc (-1 : ℝ) 1, (θ,t) ∈ (Φ i).source)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hval : TendstoUniformlyOn (fun i (y : S × ℝ) => d i * (f (Φ i y) - m i))
      (fun y => ε * y.2) L (univ ×ˢ Icc (-1 : ℝ) 1))
    (haxis : TendstoUniformlyOn (fun i (y : S × ℝ) =>
      deriv (fun t => d i * (f (Φ i (y.1,t)) - m i)) y.2)
      (fun _ => ε) L (univ ×ˢ Icc (-1 : ℝ) 1)) :
    HasCofinalTransverseSphericalNecks f := by
  intro B
  obtain ⟨i,hmB,hi,hS,hV,hA⟩ := ((hm.eventually_ge_atTop B).and
    (hd.and (hsrc.and ((Metric.tendstoUniformlyOn_iff.mp hval 1 zero_lt_one).and
      (Metric.tendstoUniformlyOn_iff.mp haxis 1 zero_lt_one))))).exists
  have hE (θ : S) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |ε * t - d i * (f (Φ i (θ,t)) - m i)| < 1 :=
    hV (θ,t) ⟨mem_univ _,ht⟩
  have hD (θ : S) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |ε - d i * deriv (fun u => f (Φ i (θ,u))) t| < 1 := by
    simpa only [Real.dist_eq, deriv_const_mul_field, deriv_sub_const] using
      hA (θ,t) ⟨mem_univ _,ht⟩
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rcases hε with rfl | rfl
  · refine ⟨m i,hmB,Φ i,-1,1,by norm_num,hS,?_,fun θ => ?_⟩
    · intro θ t ht
      have h := (abs_lt.mp (hD θ t (Ioo_subset_Icc_self ht))).2
      exact pos_of_mul_pos_right (by linarith : 0 < d i * _) hi.le
    · have h₁ := (abs_lt.mp (hE θ (-1) hl)).1
      have h₂ := (abs_lt.mp (hE θ 1 hr)).2
      constructor
      · exact sub_neg.mp (neg_of_mul_neg_right (by linarith : d i * _ < 0) hi.le)
      · exact sub_pos.mp ((mul_pos_iff_of_pos_left hi).mp (by linarith))
  · let Ψ := reverseAxialMarking.toPartialDiffeomorph.trans (Φ i)
    have he (θ : S) (t : ℝ) : Ψ (θ,t) = Φ i (θ,-t) := rfl
    refine ⟨m i,hmB,Ψ,-1,1,by norm_num,?_,?_,fun θ => ?_⟩
    · intro θ t ht
      exact ⟨trivial,hS θ (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩
    · intro θ t ht
      simp only [he]
      rw [deriv_comp_neg (fun u => f (Φ i (θ,u))) t]
      have h := (abs_lt.mp (hD θ (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)).1
      exact neg_pos.mpr (neg_of_mul_neg_right (by linarith : d i * _ < 0) hi.le)
    · rw [he,he,neg_neg]
      have h₁ := (abs_lt.mp (hE θ 1 hr)).1
      have h₂ := (abs_lt.mp (hE θ (-1) hl)).2
      constructor
      · exact sub_neg.mp (neg_of_mul_neg_right (by linarith : d i * _ < 0) hi.le)
      · exact sub_pos.mp ((mul_pos_iff_of_pos_left hi).mp (by linarith))

end BryantBlueprint
