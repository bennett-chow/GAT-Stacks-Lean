/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.CanonicalGramControl
import RicciFlow.Bamler.Score.GoodScaleSelection
import RicciFlow.Bamler.Score.HeatScoreCentering
import RicciFlow.LinearAlgebra.BilinearForm.OrthonormalTrace
/-! # One good scale for all orthonormal bases of a fixed plane

EntropyRevision iteration136, cor:canonical-score-good-scale (Chow--Koirala
source-guided analytic consequence). Actual canonical heat maps solve heat,
remain centered and satisfy the initial second-moment and combined error bound.
The selected scale precedes all subsequent basis choices. These analytic estimates
do not assert a metric product, curvature radius or geometric splitting theorem.
-/
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}

variable {s : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
namespace RicciFlow.Bamler.Score
include hK hg has hst htb hSR
/-- Every terminal Gram entry is controlled using the full ambient Fisher square. -/
theorem canonicalHeatScoreGram_terminal_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (e : ι → TangentSpace I x)
    (hON : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : (∑ i, (1 - kernelFisherForm hK has hst htb x (e i) (e i))) ≤ δ)
    (i j : ι) :
    |canonicalHeatScoreGram g K s t x (e i) (e j) t x - if i = j then 1 else 0| ≤
      2 * δ := by
  let A := kernelFisherEndomorphism hK has hst htb x
  let D : LinearMap.BilinForm ℝ (TangentSpace I x) := (metricFlatEquiv (g t) x).toLinearMap
  let C : LinearMap.BilinForm ℝ (TangentSpace I x) := D.compl₁₂ A A
  let P : LinearMap.BilinForm ℝ (TangentSpace I x) := D - C
  have hPs : P.IsSymm := (show D.IsSymm from ⟨fun v w => (g t).symm x v w⟩).sub
    (show C.IsSymm from ⟨fun v w => (g t).symm x (A v) (A w)⟩)
  have hPpos (v : TangentSpace I x) : 0 ≤ P v v := by
    have hh := kernelFisherEndomorphism_bounds hK has hst htb hg hSR x v
    exact sub_nonneg.mpr (hh.2.1.trans hh.2.2)
  have hdiag (i : ι) : P (e i) (e i) ≤
      2 * (1 - kernelFisherForm hK has hst htb x (e i) (e i)) := by
    have hn := metric_inner_self_nonneg (g t) x (e i - A (e i))
    have hpair : (g t).inner x (e i) (A (e i)) =
        kernelFisherForm hK has hst htb x (e i) (e i) :=
      kernelFisherEndomorphism_pairing hK has hst htb x (e i) (e i)
    simp only [map_sub, sub_apply, (g t).symm x (A (e i)) (e i),
      hON i i, ite_true, hpair] at hn
    change 0 ≤ 1 - _ - (_ - C (e i) (e i)) at hn
    change D (e i) (e i) - C (e i) (e i) ≤ _
    have hD : D (e i) (e i) = 1 := by
      simpa only [D, LinearEquiv.coe_toLinearMap, metricFlatEquiv_apply, ite_true] using hON i i
    rw [hD]
    linarith
  have htrace : (∑ l, P (e l) (e l)) ≤ 2 * δ := by
    calc
      _ ≤ ∑ l, 2 * (1 - kernelFisherForm hK has hst htb x (e l) (e l)) :=
        Finset.sum_le_sum (fun l _ => hdiag l)
      _ = 2 * ∑ l, (1 - kernelFisherForm hK has hst htb x (e l) (e l)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hδ (by norm_num)
  have hi (l : ι) : P (e l) (e l) ≤ ∑ m, P (e m) (e m) :=
    Finset.single_le_sum (fun m _ => hPpos (e m)) (Finset.mem_univ l)
  have hh := P.two_mul_abs_le_self_add hPs hPpos (e i) (e j)
  have hb : |P (e i) (e j)| ≤ 2 * δ := by linarith [hi i, hi j]
  simpa only [P, LinearMap.sub_apply, D, C, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_toLinearMap, metricFlatEquiv_apply, hON, canonicalHeatScoreGram,
    canonicalHeatScore_gradient_eq_endomorphism hK has hst htb, A, abs_sub_comm] using hb
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
/-- Explicit sufficient constant in the source good-scale analytic estimate. -/
def goodScaleAnalyticConstant (k : ℕ) (θ : ℝ) : ℝ :=
  2 + 3 * (k : ℝ) + (1 + 1 / Real.log (θ⁻¹)) / 2 +
    Real.sqrt (2 * Real.pi * (1 + 1 / Real.log (θ⁻¹))) * (k : ℝ) * Real.sqrt (k : ℝ)
/-- The actual terminal maximum plus space-time Gram and unweighted Hessian errors. -/
def canonicalHeatScoreSplittingError {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (e : ι → TangentSpace I x) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι =>
    |canonicalHeatScoreGram g K s t x (e p.1) (e p.2) t x - if p.1 = p.2 then 1 else 0|)) +
    (1 / (t - s)) * (∫ r in s..t, ∫ y, ∑ i, ∑ j,
      |canonicalHeatScoreGram g K s t x (e i) (e j) r y - if i = j then 1 else 0|
        ∂conjugateKernelMeasure g K t x r) +
    (∫ r in s..t, ∫ y, ∑ i, canonicalHeatScoreHessianNormSq g K s t x (e i) r y
      ∂conjugateKernelMeasure g K t x r)
include hK hg has hst htb hSR
/-- Actual trace budgets imply the exact combined analytic error bound. -/
theorem canonicalHeatScoreSplittingError_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (x : M) (e : ι → TangentSpace I x)
    (hON : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0)
    {θ δ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : (∑ i, (1 - kernelFisherForm hK has hst htb x (e i) (e i))) ≤ δ)
    (hρ : (∑ i, (canonicalHeatScoreDirichletForm hK hg has hst htb x (e i) (e i) -
      kernelFisherForm hK has hst htb x (e i) (e i))) ≤ δ / Real.log (θ⁻¹)) :
    canonicalHeatScoreSplittingError g K s t x e ≤
      goodScaleAnalyticConstant (Fintype.card ι) θ * Real.sqrt δ := by
  let H := ∫ r in s..t, ∫ y, ∑ i, canonicalHeatScoreHessianNormSq g K s t x (e i) r y
    ∂conjugateKernelMeasure g K t x r
  let k : ℝ := Fintype.card ι
  let A := 1 + 1 / Real.log (θ⁻¹)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hlog : 0 < Real.log (θ⁻¹) := Real.log_pos ((one_lt_inv₀ hθ).mpr hθ1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hprod := (canonicalHeatScoreProduction_sum_bounds hK hg has hst htb x
    Finset.univ e (fun i _ => by simpa using hON i i) δ (δ / Real.log (θ⁻¹))
      hδ hρ hSR).1
  have hH : H ≤ A * δ / 2 := by
    change 2 * H ≤ _ at hprod
    have he : δ + δ / Real.log (θ⁻¹) = A * δ := by dsimp [A]; ring
    rw [he] at hprod
    linarith
  have hmax : (Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι =>
      |canonicalHeatScoreGram g K s t x (e p.1) (e p.2) t x -
        if p.1 = p.2 then 1 else 0|)) ≤ 2 * δ :=
    Finset.sup'_le _ _ (fun p _ =>
      canonicalHeatScoreGram_terminal_error_le hK hg has hst htb hSR x e hON hδ p.1 p.2)
  have hgram := canonicalHeatScoreGram_control hK hg has hst htb hSR x e hON hδ
  change _ ≤ 3 * k * δ + 2 * Real.sqrt Real.pi * k * Real.sqrt (k * H) at hgram
  have hroot : 2 * Real.sqrt Real.pi * k * Real.sqrt (k * H) ≤
      Real.sqrt (2 * Real.pi * A) * k * Real.sqrt k * Real.sqrt δ := by
    calc
      _ ≤ 2 * Real.sqrt Real.pi * k * Real.sqrt (k * (A * δ / 2)) := by gcongr
      _ = _ := by
        have he : (2 * Real.sqrt Real.pi * k * Real.sqrt (k * (A * δ / 2))) ^ 2 =
            (Real.sqrt (2 * Real.pi * A) * k * Real.sqrt k * Real.sqrt δ) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ k * (A * δ / 2)),
            Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * A),
            Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hk, Real.sq_sqrt hδ0.le]
          ring
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he
  have hd : δ ≤ Real.sqrt δ := by
    have hs := Real.sq_sqrt hδ0.le
    have hn := Real.sqrt_nonneg δ
    nlinarith
  have hcoef : 0 ≤ 2 + 3 * k + A / 2 := by positivity
  calc
    canonicalHeatScoreSplittingError g K s t x e ≤
        2 * δ + (3 * k * δ + 2 * Real.sqrt Real.pi * k * Real.sqrt (k * H)) + H :=
      add_le_add (add_le_add hmax hgram) le_rfl
    _ ≤ 2 * δ + (3 * k * δ +
        Real.sqrt (2 * Real.pi * A) * k * Real.sqrt k * Real.sqrt δ) + A * δ / 2 :=
      add_le_add (add_le_add le_rfl (add_le_add le_rfl hroot)) hH
    _ = (2 + 3 * k + A / 2) * δ +
        Real.sqrt (2 * Real.pi * A) * k * Real.sqrt k * Real.sqrt δ := by ring
    _ ≤ (2 + 3 * k + A / 2) * Real.sqrt δ +
        Real.sqrt (2 * Real.pi * A) * k * Real.sqrt k * Real.sqrt δ :=
      add_le_add (mul_le_mul_of_nonneg_left hd hcoef) le_rfl
    _ = goodScaleAnalyticConstant (Fintype.card ι) θ * Real.sqrt δ := by
      dsimp [goodScaleAnalyticConstant, k, A]
      ring
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
include hK hg htb
/-- One scale works for every orthonormal basis of the same fixed plane.
Nonemptiness of every new basis is derived from the reference basis.
The maps, means, moments and all three errors use the given heat kernel. -/
theorem exists_canonicalHeatScore_good_scale
    {T θ δ : ℝ} (hT : 0 < T) (hTa : T ≤ t - a)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRic : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : M) (S : Submodule ℝ (TangentSpace I x)) (B₀ : Module.Basis ι ℝ S)
    (hB₀ : ∀ i j, (g t).inner x (B₀ i) (B₀ j) = if i = j then 1 else 0)
    (hδ : (∑ i, (1 - kernelFisherScale g K t x (B₀ i) (B₀ i) T)) ≤ δ) :
    ∃ τ ∈ Ioo (θ * T) T,
      ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Module.Basis κ ℝ S),
      let : Nonempty κ := Fintype.card_pos_iff.mp (by
        rw [← Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis B₀]
        exact Fintype.card_pos)
      (∀ i j, (g t).inner x (B i) (B j) = if i = j then 1 else 0) →
      (∀ i, IsHeatSolution g (t - τ) t
        (fun y => 2 * τ * kernelScore (I := I) K t (t - τ) x (B i) y)
        (canonicalHeatScore g K (t - τ) t x (B i))) ∧
      (∀ i r, r ∈ Icc (t - τ) t →
        (∫ y, canonicalHeatScore g K (t - τ) t x (B i) r y
          ∂conjugateKernelMeasure g K t x r) = 0) ∧
      (∀ i, (1 / τ) * (∫ y, (canonicalHeatScore g K (t - τ) t x (B i) (t - τ) y) ^ 2
        ∂conjugateKernelMeasure g K t x (t - τ)) ≤ 2) ∧
      canonicalHeatScoreSplittingError g K (t - τ) t x (fun i => (B i : TangentSpace I x)) ≤
        goodScaleAnalyticConstant (Fintype.card ι) θ * Real.sqrt δ := by
  obtain ⟨hdef, τ, hτ, _hprod0, hprod⟩ :=
    exists_kernelFisher_fixed_plane_good_scale hK hg htb hT hTa hθ hθ1 hRic x S B₀ hB₀ hδ
  have hτ' : τ ∈ Ioc 0 (t - a) := ⟨(mul_pos hθ hT).trans hτ.1, hτ.2.le.trans hTa⟩
  have has' : a ≤ t - τ := by linarith [hτ'.2]
  have hst' : t - τ < t := by linarith [hτ'.1]
  have hRic' : ∀ r ∈ Ioo (t - τ) t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r :=
    fun r hr => hRic r ⟨has'.trans_lt hr.1, hr.2⟩
  have hb0 := hdef τ ⟨hτ.1.le, hτ.2.le⟩
  simp_rw [kernelFisherScale_eq hK htb hτ'] at hb0 hprod
  simp_rw [kernelScoreDirichletScale_eq hK hg htb hτ'] at hprod
  refine ⟨τ, hτ, ?_⟩
  intro κ _ _ B _ hB
  let P : LinearMap.BilinForm ℝ S :=
    (metricFlatEquiv (g t) x).toLinearMap.compl₁₂ S.subtype S.subtype
  let F : LinearMap.BilinForm ℝ S :=
    (kernelFisherForm hK has' hst' htb x).compl₁₂ S.subtype S.subtype
  let D : LinearMap.BilinForm ℝ S :=
    (canonicalHeatScoreDirichletForm hK hg has' hst' htb x).compl₁₂ S.subtype S.subtype
  have hPs : P.IsSymm := ⟨fun v w => (g t).symm x v w⟩
  have hP0 : ∀ i j, P (B₀ i) (B₀ j) = if i = j then 1 else 0 := hB₀
  have hPB : ∀ i j, P (B i) (B j) = if i = j then 1 else 0 := hB
  have hF := P.sum_diag_eq_of_orthonormal_bases F hPs B₀ B hP0 hPB
  have hD := P.sum_diag_eq_of_orthonormal_bases D hPs B₀ B hP0 hPB
  have hcard : Fintype.card ι = Fintype.card κ :=
    (Module.finrank_eq_card_basis B₀).symm.trans (Module.finrank_eq_card_basis B)
  have hd : (∑ i, (1 - kernelFisherForm hK has' hst' htb x (B i) (B i))) ≤ δ := by
    change (∑ i, (1 - F (B₀ i) (B₀ i))) ≤ δ at hb0
    change (∑ i, (1 - F (B i) (B i))) ≤ δ
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hF, hcard] using hb0
  have hp : (∑ i, (canonicalHeatScoreDirichletForm hK hg has' hst' htb x (B i) (B i) -
      kernelFisherForm hK has' hst' htb x (B i) (B i))) ≤ δ / Real.log (θ⁻¹) := by
    change (∑ i, (D (B₀ i) (B₀ i) - F (B₀ i) (B₀ i))) ≤ _ at hprod
    change (∑ i, (D (B i) (B i) - F (B i) (B i))) ≤ _
    simpa only [Finset.sum_sub_distrib, hF, hD] using hprod
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [sub_sub_cancel] using canonicalHeatScore_solves hK has' hst' htb x (B i)
  · intro i r hr
    exact canonicalHeatScore_centered hK has' hst' htb x (B i) hr
  · intro i
    simpa only [sub_sub_cancel] using canonicalHeatScore_initial_secondMoment_le
      hK hg has' hst' htb hRic' x (B i) (by simpa using hB i i)
  · rw [hcard]
    exact canonicalHeatScoreSplittingError_le hK hg has' hst' htb hRic' x
      (fun i => (B i : TangentSpace I x)) hB hθ hθ1 hδ0 hδ1 hd hp
end RicciFlow.Bamler.Score
