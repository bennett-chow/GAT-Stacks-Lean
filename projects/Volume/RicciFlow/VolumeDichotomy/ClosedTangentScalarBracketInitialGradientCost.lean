/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPerelmanHessianEnergy

/-! # The source Hessian cost from initial C1 data and the actual scalar error

The cost depends on the actual initial test gradient and the original
single-pole bracket error. It does not assume a uniform weighted Hessian
budget, an all-poles entropy floor or a numerical gap cost.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A true initial gradient bound pays the weighted initial-row energy by
the same kernel's scalar bracket error. Integrability is derived. -/
theorem closedTangent_initial_perelman_gradient_cost_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T C : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hC : 0 ≤ C) (hgrad : ∀ x, normGradSqFun (S.base.metric t) u x ≤ C) :
    let g := S.base.metric t
    let ν := conjugateKernelMeasure S.base.metric K T p t
    let w (x : M) := perelmanDifferentialBracket g (T-t) (kernelPotential S.base.metric K t T p) x
    Integrable (fun x => (|W| - w x)*normGradSqFun g u x) ν ∧
      Integrable (fun x => |w x-W|) ν ∧
      (∫ x, (|W| - w x)*normGradSqFun g u x ∂ν) ≤
        C*(2*|W| + ∫ x, |w x-W| ∂ν) := by
  intro g ν w
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hf := kernelPotential_contMDiff hK hat htT hTb p
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g (T-t) hf).continuous
  have hA : Continuous (fun x => |W| - w x) := continuous_const.sub hw
  have hE : Continuous (fun x => |w x-W|) := (hw.sub continuous_const).abs
  have hAi : Integrable (fun x => |W| - w x) ν :=
    hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEi : Integrable (fun x => |w x-W|) ν :=
    hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : Integrable (fun x => (|W| - w x)*normGradSqFun g u x) ν :=
    (hA.mul (normGradSqFun_contMDiff g hu).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cap := integral_mono hI (hAi.const_mul C) (fun x => by
    have hn := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat htT hTb p x
    have coeff : 0 ≤ |W| - w x := sub_nonneg.mpr (hn.trans (abs_nonneg W))
    calc
      (|W| - w x)*normGradSqFun g u x ≤ (|W| - w x)*C :=
        mul_le_mul_of_nonneg_left (hgrad x) coeff
      _ = C*(|W| - w x) := mul_comm _ _)
  rw [integral_const_mul] at cap
  have moment := integral_mono hAi ((integrable_const (2*|W|)).add hEi) (fun x => by
    change |W| - w x ≤ 2*|W| + |w x-W|
    have h₁ := neg_le_abs (w x-W)
    have h₂ := neg_le_abs W
    linarith only [h₁,h₂])
  have constant : (∫ _x : M, (2*|W| : ℝ) ∂ν) = 2*|W| := by simp
  change (∫ x, |W| - w x ∂ν) ≤ ∫ x, 2*|W| + |w x-W| ∂ν at moment
  rw [integral_add (integrable_const _) hEi,constant] at moment
  exact ⟨hI,hEi,cap.trans (mul_le_mul_of_nonneg_left moment hC)⟩

/-- The actual spacetime scalar-defect Hessian moment is controlled by
initial C1 size and the literal initial scalar bracket error. -/
theorem closedTangent_scalar_defect_hessian_energy_of_initial_gradient_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T C : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hC : 0 ≤ C) (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r)
      (kernelPotential g K r T p) x
    let A (r : ℝ) (x : M) := |W-w r x| * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (A r) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, A r x ∂ν r) (Icc c d) ∧
      2*(∫ r in c..d, ∫ x, A r x ∂ν r) ≤ C*(2*|W| + ∫ x, |w c x-W| ∂ν c) := by
  intro g ν w A
  have hh := closedTangent_scalar_defect_hessian_energy S hS hflow hg hK
    hac hcd hdT hTb hcarrier p W u hu hheat
  have huc : ContMDiff I 𝓘(ℝ) ∞ (u c) := hu.comp_contMDiff
    (f := fun x : M => (c,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨left_mem_Icc.mpr hcd,mem_univ _⟩)
  have initial := closedTangent_initial_perelman_gradient_cost_le S hS hflow hg hK hac
    (hcd.trans_lt hdT) hTb p W (u c) huc hC hgrad
  exact ⟨hh.1,hh.2.1,hh.2.2.trans initial.2.2⟩

end RicciFlow.VolumeDichotomy
