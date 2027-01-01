/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualCommutatorPairing
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTensorCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGreenTime

/-! # Actual dual comparison cost with signed scalar cancellation retained -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem signed_forcing_cost_le {X : Type*} [MeasurableSpace X]
    (ν : ℝ → Measure X) (F S Q : ℝ → X → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hF : ∀ t ∈ Icc c d, Integrable (F t) (ν t))
    (hS : ∀ t ∈ Icc c d, Integrable (S t) (ν t))
    (hQ : ∀ t ∈ Icc c d, Integrable (Q t) (ν t))
    (hFt : IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume c d)
    (hSt : IntervalIntegrable (fun t => ∫ x, S t x ∂ν t) volume c d)
    (hQt : IntervalIntegrable (fun t => ∫ x, Q t x ∂ν t) volume c d)
    (hbound : ∀ t ∈ Icc c d, ∀ x, |F t x + S t x| ≤ Q t x) :
    |∫ t in c..d, ∫ x, F t x ∂ν t| ≤ (∫ t in c..d, ∫ x, Q t x ∂ν t)+
      |∫ t in c..d, ∫ x, S t x ∂ν t| := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t => ∫ x, F t x+S t x ∂ν t) hcd
    (Eventually.of_forall fun t ht => by
      have hts : t ∈ Icc c d := ⟨ht.1.le,ht.2⟩
      exact MeasureTheory.norm_integral_le_of_norm_le
        (f := fun x => F t x+S t x) (hQ t hts)
        (Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using hbound t hts x)) hQt
  have heq : (∫ t in c..d, ∫ x, F t x+S t x ∂ν t) =
      (∫ t in c..d, ∫ x, F t x ∂ν t)+(∫ t in c..d, ∫ x, S t x ∂ν t) := by
    calc
      _ = ∫ t in c..d, (∫ x, F t x ∂ν t)+(∫ x, S t x ∂ν t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hts : t ∈ Icc c d := by simpa only [uIcc_of_le hcd] using ht
        exact integral_add (hF t hts) (hS t hts)
      _ = _ := intervalIntegral.integral_add hFt hSt
  rw [heq,Real.norm_eq_abs] at hnorm
  have htriangle : |∫ t in c..d, ∫ x, F t x ∂ν t| ≤
      |(∫ t in c..d, ∫ x, F t x ∂ν t)+(∫ t in c..d, ∫ x, S t x ∂ν t)|+
        |∫ t in c..d, ∫ x, S t x ∂ν t| := by
    convert abs_sub_le ((∫ t in c..d, ∫ x, F t x ∂ν t)+
      (∫ t in c..d, ∫ x, S t x ∂ν t)) 0 (∫ t in c..d, ∫ x, S t x ∂ν t) using 1 <;>
      simp only [add_sub_cancel_right,sub_zero,zero_sub,abs_neg]
  exact htriangle.trans (add_le_add hnorm le_rfl)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual terminal heat-comparison pairing is bounded by the genuine
tensor-energy cost plus the absolute value of the signed scalar pairing.
The scalar source is not replaced by its absolute spacetime integral. -/
theorem closedTangent_actual_scalar_commutator_dual_cost
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T A C : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hamp : ∀ x, |ψ x| ≤ A)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ x,
      HasDerivAt (fun t => u t x) (sliceLaplacian S.base.metric r (u r) x) r)
    (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C) :
    let g := S.base.metric
    let f (r : ℝ) := kernelPotential g K r T p
    let E₀ (r : ℝ) (x : M) := W-perelmanDifferentialBracket (g r) (T-r) (f r) x
    let B (r : ℝ) (x : M) := (T-r)*(sliceLaplacian g r (u r) x-
      (g r).inner x (gradientFun (g r) (f r) x) (gradientFun (g r) (u r) x))
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let R (r : ℝ) := ∫ x, v r x*(g r).inner x (gradientFun (g r) (E₀ r) x)
      (gradientFun (g r) (u r) x) ∂ν r
    IntervalIntegrable R volume c d ∧
      IntervalIntegrable (fun r => ∫ x, kernelSolitonDefectSq g K r T p x ∂ν r) volume c d ∧
      |(∫ x, B d x*ψ x ∂ν d)-(∫ x, kernelEvolution g K c (B c) d x*ψ x ∂ν d)| ≤
        2*A*(T-c)*Real.sqrt (∫ r in c..d, ∫ x, kernelSolitonDefectSq g K r T p x ∂ν r)*
          Real.sqrt (C/2)+|∫ r in c..d, R r| := by
  intro g f E₀ B ν v R
  let Z (r : ℝ) (x : M) := metricRicciAt (g r) x+hessTensorAt (g r) (f r) x-
    (1/(2*(T-r))) • metricTensor0S (g r) x
  let F (r : ℝ) (x : M) := (2*(T-r)*inner0S (g r) x 2 (Z r x)
      (hessTensorAt (g r) (u r) x)-
    (g r).inner x (gradientFun (g r) (E₀ r) x) (gradientFun (g r) (u r) x))*v r x
  let G (r : ℝ) (x : M) := v r x*(g r).inner x
    (gradientFun (g r) (E₀ r) x) (gradientFun (g r) (u r) x)
  let Q (r : ℝ) (x : M) := 2* |v r x| *(T-r)*
    Real.sqrt (kernelSolitonDefectSq g K r T p x)*
      Real.sqrt (normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x))
  have hsub : Ioo c d ⊆ Ioo a T := fun r hr => ⟨hac.trans_lt hr.1,hr.2.trans hdT⟩
  have hcost := closedTangent_doob_dual_tensor_cost_le S hS hg hK hac hcd hdT hTb
    (hsub.trans hflow) hcarrier p hψ hamp u hu hheat hgrad
  have hcomparison := closedTangent_actual_scalar_commutator_heat_comparison S hS hflow
    hg hK hac hcd hdT hTb hcarrier p W hψ u hu hheat
  have he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry E₀) (Icc c d ×ˢ univ) :=
    contMDiffOn_const.sub (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p)
  have hv := closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ
  have hgreen := closedTangent_source_defect_weighted_green_multiplier_time hK hg hac
    hcd.le hdT hTb p E₀ u v he hu hv
  have hspaceG (r : ℝ) (hr : r ∈ Icc c d) : Integrable (G r) (ν r) := by
    have smooth (q : ℝ → M → ℝ)
        (hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc c d ×ˢ univ)) :
        ContMDiff I 𝓘(ℝ) ∞ (q r) := hq.comp_contMDiff
      (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact (closedTangent_source_defect_weighted_green_multiplier hK (hac.trans hr.1)
      (hr.2.trans_lt hdT) hTb p (E₀ r) (u r) (v r) (smooth E₀ he) (smooth u hu) (smooth v hv)).1
  have hQi : IntervalIntegrable (fun r => ∫ x, Q r x ∂ν r) volume c d :=
    IntegrableOn.intervalIntegrable (by simpa only [uIcc_of_le hcd.le] using hcost.2.1)
  have hb := signed_forcing_cost_le ν F G Q hcd.le hcomparison.1 hspaceG hcost.1
    hcomparison.2.1 hgreen.1 hQi (by
      intro r hr x
      have ht : r < T := hr.2.trans_lt hdT
      have hh := closedTangent_soliton_tensor_pairing_abs_le_envelope g K ht p (u r) x (v r x)
      have heq : F r x+G r x = 2*(T-r)*v r x*inner0S (g r) x 2 (Z r x)
          (hessTensorAt (g r) (u r) x) := by dsimp only [F,G]; ring
      rw [heq]
      exact hh)
  refine ⟨hgreen.1,hcost.2.2.1,?_⟩
  rw [hcomparison.2.2]
  exact hb.trans (add_le_add hcost.2.2.2 le_rfl)

end RicciFlow.VolumeDichotomy
