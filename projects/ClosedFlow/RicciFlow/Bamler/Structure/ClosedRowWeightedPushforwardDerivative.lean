/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassChildren
import RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardCore

/-! # Derivative bound for the Gram-weighted pushforward

Proof of `ClosedRowWeightedPushforwardDerivativeStatement`, Bamler III
(arXiv:2009.03243v2), Proposition 17.3; good-fiber note. With
`X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a` one has `dy_b(X_j) = w δ_{jb}`, so
`∂_jψ(y) w = ⟨∇(ψ ∘ y), X_j⟩`; the adjugate integration-by-parts estimate
then bounds `∫ ∂_jψ dμ_t` by `16 ∫ (1 + Σ |∇² y_a| + |∇ f|) dν_t`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Integral
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

section Chain
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_comp_plane {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : M → ℝ × ℝ} {Ψ : ℝ × ℝ → F'} {q : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) f q) (hΨ : DifferentiableAt ℝ Ψ (f q))
    (w : TangentSpace I q) :
    mvfderiv I (Ψ ∘ f) q w = fderiv ℝ Ψ (f q) (mfderiv I 𝓘(ℝ, ℝ × ℝ) f q w) := by
  have h := hΨ.hasFDerivAt.hasMFDerivAt.comp q hf.hasMFDerivAt
  change mfderiv I 𝓘(ℝ, F') (Ψ ∘ f) q w = _
  rw [h.mfderiv]
  rfl

/-- Chain rule for a planar test composed with a pair of smooth functions, paired
with a gradient. -/
theorem gramPair_planar_comp (g : SmoothRiemannianMetric I M) {y₀ y₁ c : M → ℝ}
    (h₀ : ContMDiff I 𝓘(ℝ) ∞ y₀) (h₁ : ContMDiff I 𝓘(ℝ) ∞ y₁) {ψ : ℝ × ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (x : M) :
    gramPair g (fun z => ψ (y₀ z, y₁ z)) c x =
      fderiv ℝ ψ (y₀ x, y₁ x) (gramPair g y₀ c x, gramPair g y₁ c x) := by
  have hY : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (fun z => (y₀ z, y₁ z)) x :=
    (h₀.mdifferentiableAt (by simp)).prodMk_space (h₁.mdifferentiableAt (by simp))
  set w := gradientFun g c x
  have hc (a : M → ℝ) : gramPair g a c x = mvfderiv I a x w := inner_gradientFun g a x w
  have hfst := mvfderiv_comp_plane hY differentiableAt_fst w
  have hsnd := mvfderiv_comp_plane hY differentiableAt_snd w
  rw [fderiv_fst] at hfst
  rw [fderiv_snd] at hsnd
  rw [hc, hc, hc]
  change mvfderiv I (ψ ∘ fun z => (y₀ z, y₁ z)) x w = _
  rw [mvfderiv_comp_plane hY (hψ _) w]
  congr 1
  exact Prod.ext hfst.symm hsnd.symm

end Chain

private theorem planar_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (p q : ℝ) :
    L (p, q) = p * L (1, 0) + q * L (0, 1) := by
  rw [show ((p, q) : ℝ × ℝ) = p • ((1 : ℝ), (0 : ℝ)) + q • ((0 : ℝ), (1 : ℝ)) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem closedRowWeightedPushforwardDerivative :
    ClosedRowWeightedPushforwardDerivativeStatement.{u, uE} := by
  refine ⟨16, ?_⟩
  intro E _ _ _ hdim X δ y htime hδ hδ4 hstart hreg hy t ht ψ hψ v hv
  set g := X.data.S.base.metric
  set p := X.data.basepoint
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    have hK := X.isKernel
    rw [htime] at hK
    exact hK
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ4]
  have hband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ4]
  have has : X.kernelStart ≤ t := hstart.trans hband.1
  have hlt : t < 0 := by linarith only [ht.2]
  have hys : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y a t) := fun a =>
    splitting_component_contMDiff (hy.smooth a) hband
  set Y : X.data.M → ℝ × ℝ := fun x => (y 0 t x, y 1 t x)
  set h : X.data.M → ℝ := fun x => ψ (y 0 t x, y 1 t x)
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h :=
    hψ.1.comp_contMDiff ((hys 0).prodMk_space (hys 1))
  have hh1 : ∀ x, |h x| ≤ 1 := fun x => by
    rw [abs_le]
    exact ⟨by linarith [(hψ.2.2 (Y x)).1], (hψ.2.2 (Y x)).2⟩
  have hGc : ∀ a b, Continuous (gramPair (g t) (y a t) (y b t)) := fun a b =>
    (gramPair_contMDiff (g t) (hys a) (hys b)).continuous
  have hS0 : ∀ x, 0 ≤ gramPair (g t) (y 0 t) (y 0 t) x + gramPair (g t) (y 1 t) (y 1 t) x :=
    fun x => add_nonneg (gramPair_self_nonneg _ _ _) (gramPair_self_nonneg _ _ _)
  have hw : ∀ x, closedRowGramWeight X y t x =
      (gramPair (g t) (y 0 t) (y 0 t) x * gramPair (g t) (y 1 t) (y 1 t) x -
        gramPair (g t) (y 0 t) (y 1 t) x * gramPair (g t) (y 1 t) (y 0 t) x) *
      gramWeightInv (gramPair (g t) (y 0 t) (y 0 t) x + gramPair (g t) (y 1 t) (y 1 t) x) := by
    intro x
    simp only [closedRowGramWeight, gramWeightInv, div_eq_mul_inv, add_assoc]
    rfl
  have hw0 : ∀ x, 0 ≤ closedRowGramWeight X y t x := by
    intro x
    rw [hw]
    have h00 := gramPair_self_nonneg (g t) (y 0 t) x
    have h11 := gramPair_self_nonneg (g t) (y 1 t) x
    have hcs : |gramPair (g t) (y 0 t) (y 1 t) x| ≤ Real.sqrt (gramPair (g t) (y 0 t) (y 0 t) x) *
        Real.sqrt (gramPair (g t) (y 1 t) (y 1 t) x) :=
      _root_.DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
        (g t) x (gradientFun (g t) (y 0 t) x) (gradientFun (g t) (y 1 t) x)
    have hsq : gramPair (g t) (y 0 t) (y 1 t) x ^ 2 ≤
        gramPair (g t) (y 0 t) (y 0 t) x * gramPair (g t) (y 1 t) (y 1 t) x := by
      have h2 := sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
      rw [mul_pow, Real.sq_sqrt h00, Real.sq_sqrt h11] at h2
      exact h2
    rw [gramPair_comm (g t) (y 1 t) (y 0 t) x]
    apply mul_nonneg (by nlinarith)
    rw [gramWeightInv]
    positivity
  have hwc : Continuous (closedRowGramWeight X y t) := by
    rw [funext hw]
    refine (((hGc 0 0).mul (hGc 1 1)).sub ((hGc 0 1).mul (hGc 1 0))).mul ?_
    exact ((continuous_const.add ((hGc 0 0).add (hGc 1 1))).pow 2).inv₀ fun x =>
      pow_ne_zero 2 (by simp only [Pi.add_apply]; linarith [hS0 x])
  have hmeas : Measurable fun x => ENNReal.ofReal (closedRowGramWeight X y t x) :=
    hwc.measurable.ennreal_ofReal
  have hYc : Continuous Y := (hys 0).continuous.prodMk (hys 1).continuous
  have hDc : Continuous fun z => fderiv ℝ ψ z v :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLHS : (∫ z, fderiv ℝ ψ z v ∂closedRowWeightedPushforward X y t) =
      ∫ x, closedRowGramWeight X y t x * fderiv ℝ ψ (Y x) v ∂closedRowConjugate X t := by
    rw [closedRowWeightedPushforward, integral_map hYc.aemeasurable hDc.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul]
  rw [hLHS]
  have hc (c : X.data.M → ℝ) (x : X.data.M) : gramPair (g t) h c x =
      fderiv ℝ ψ (Y x) (gramPair (g t) (y 0 t) c x, gramPair (g t) (y 1 t) c x) :=
    gramPair_planar_comp (g t) (hys 0) (hys 1) hψd x
  have hcore := fun (u w : X.data.M → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
      (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) =>
    ofReal_abs_integral_adjugate_le hK has hlt le_rfl p hdim hh hu hw hh1
  rcases hv with rfl | hv
  · have hpt : ∀ x, closedRowGramWeight X y t x * fderiv ℝ ψ (Y x) (1, 0) =
        gramCoeff (g t) (y 0 t) (y 1 t) (y 1 t) (y 1 t) x * gramPair (g t) h (y 0 t) x -
          gramCoeff (g t) (y 0 t) (y 1 t) (y 0 t) (y 1 t) x * gramPair (g t) h (y 1 t) x := by
      intro x
      rw [hc, hc, planar_clm_apply _ (gramPair (g t) (y 0 t) (y 0 t) x),
        planar_clm_apply _ (gramPair (g t) (y 0 t) (y 1 t) x), hw]
      simp only [gramCoeff]
      rw [gramPair_comm (g t) (y 1 t) (y 0 t) x]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt)]
    refine (hcore (y 0 t) (y 1 t) (hys 0) (hys 1)).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [closedRowDerivativeLoad, Fin.sum_univ_two, hessNorm, add_assoc]
    rfl
  · rw [mem_singleton_iff] at hv
    subst hv
    have hpt : ∀ x, closedRowGramWeight X y t x * fderiv ℝ ψ (Y x) (0, 1) =
        gramCoeff (g t) (y 1 t) (y 0 t) (y 0 t) (y 0 t) x * gramPair (g t) h (y 1 t) x -
          gramCoeff (g t) (y 1 t) (y 0 t) (y 1 t) (y 0 t) x * gramPair (g t) h (y 0 t) x := by
      intro x
      rw [hc, hc, planar_clm_apply _ (gramPair (g t) (y 0 t) (y 0 t) x),
        planar_clm_apply _ (gramPair (g t) (y 0 t) (y 1 t) x), hw]
      simp only [gramCoeff]
      rw [gramPair_comm (g t) (y 1 t) (y 0 t) x,
        add_comm (gramPair (g t) (y 1 t) (y 1 t) x)]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt)]
    refine (hcore (y 1 t) (y 0 t) (hys 1) (hys 0)).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [closedRowDerivativeLoad, Fin.sum_univ_two, hessNorm]
    ring

end RicciFlow.Bamler.Structure
