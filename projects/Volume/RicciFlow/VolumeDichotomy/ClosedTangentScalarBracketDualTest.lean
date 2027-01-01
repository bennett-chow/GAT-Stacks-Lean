/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelAdjointTerminalData
import RicciFlow.Topology.FiberBundle.Hausdorff
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSourceGreen

/-! # The literal adjoint dual test for the original conjugate probability

The numerator evolves the true terminal payload `psi * rho(d)` by the
same original kernel. Dividing by the original positive distinguished
density produces its Doob dual. Smooth terminal data give genuine joint
smoothness through the terminal face by the proved native adjoint law.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual terminal-data adjoint density divided by the same original
distinguished conjugate density. No normalized replacement kernel occurs. -/
def closedTangentDoobDualTest (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T : ℝ) (p : M) (d : ℝ) (ψ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  adjointEvolution g K d (fun y => ψ y*K p T y d) t x / K p T x t

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The true terminal trace is the prescribed scalar test itself. -/
theorem closedTangent_doob_dual_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (had : a ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (ψ : M → ℝ) (x : M) : closedTangentDoobDualTest g K T p d ψ d x = ψ x := by
  simp only [closedTangentDoobDualTest,adjointEvolution,ite_true]
  exact mul_div_cancel_right₀ _ (hK.positive d T had hdT hTb p x).ne'

/-- Endpoint joint smoothness is derived from the native actual adjoint
terminal-data law; only spatial smoothness of the prescribed test is input. -/
theorem closedTangent_doob_dual_joint_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (closedTangentDoobDualTest g K T p d ψ)) (Icc c d ×ˢ univ) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let payload (y : M) := ψ y*K p T y d
  have hρd : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y d) :=
    (hK.smooth.contMDiffOn_fixed_pole hTb p).comp_contMDiff
      (f := fun y : M => (d,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨hac.trans hcd.le,hdT⟩,mem_univ _⟩)
  have hpayload : ContMDiff I 𝓘(ℝ) ∞ payload := hψ.mul hρd
  have hdata := hK.adjointTerminalDataLaw hg d
    ⟨hac.trans_lt hcd,hdT.le.trans hTb⟩ payload hpayload.continuous
  have hnum := (hdata.2.2.2.2 hpayload).mono
    (prod_mono (Icc_subset_Icc hac le_rfl) Subset.rfl)
  have hden := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono (fun t (ht : t ∈ Icc c d) => ⟨hac.trans ht.1,ht.2.trans_lt hdT⟩) Subset.rfl)
  have hnz (z : ℝ × M) (hz : z ∈ Icc c d ×ˢ (univ : Set M)) : K p T z.2 z.1 ≠ 0 :=
    (hK.positive z.1 T (hac.trans hz.1.1) (hz.1.2.trans_lt hdT) hTb p z.2).ne'
  change ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
    (fun z : ℝ × M => adjointEvolution g K d payload z.1 z.2 / K p T z.2 z.1) _
  exact hnum.div₀ hden hnz

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Kernel composition bounds the true dual on the whole source by the
terminal test's amplitude, without an arbitrary-pole entropy lower bound. -/
theorem closedTangent_doob_dual_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t d T A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htd : t ≤ d) (hdT : d < T)
    (hTb : T ≤ b) (p : M) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hamp : ∀ y, |ψ y| ≤ A) (x : M) : |closedTangentDoobDualTest g K T p d ψ t x| ≤ A := by
  rcases htd.eq_or_lt with same | htd
  · subst t
    rw [closedTangent_doob_dual_terminal hK hat hdT hTb p ψ x]
    exact hamp x
  let μ := sliceVolume g d
  let ρ (y : M) := K p T y d
  have had := hat.trans htd.le
  have hdb := hdT.le.trans hTb
  have hρ : Continuous ρ :=
    ((hK.smooth.contMDiffOn_fixed_pole hTb p).comp_contMDiff
      (f := fun y : M => (d,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨had,hdT⟩,mem_univ _⟩)).continuous
  have hi := hK.integrableLater t d hat htd hdb x (fun y => ψ y*ρ y) (hψ.mul hρ)
  have hj := hK.integrableLater t d hat htd hdb x ρ hρ
  have hcomp : (∫ y, K y d x t*ρ y ∂μ) = K p T x t := by
    rw [hK.composition t d T hat htd hdT hTb p x]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  have hb := integral_mono hi.norm (hj.const_mul A) (fun y => by
    have hk := hK.positive t d hat htd hdb y x
    have hr : 0 < ρ y := hK.positive d T had hdT hTb p y
    change ‖K y d x t*(ψ y*ρ y)‖ ≤ A*(K y d x t*ρ y)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hk,abs_of_pos hr]
    calc
      _ ≤ K y d x t*(A*ρ y) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hamp y) hr.le) hk.le
      _ = _ := by ring)
  rw [integral_const_mul,hcomp] at hb
  have hnorm : |∫ y, K y d x t*(ψ y*ρ y) ∂μ| ≤ A*K p T x t := by
    have hn := MeasureTheory.norm_integral_le_integral_norm (μ := μ)
      (fun y => K y d x t*(ψ y*ρ y))
    have hn' : |∫ y, K y d x t*(ψ y*ρ y) ∂μ| ≤
        ∫ y, ‖K y d x t*(ψ y*ρ y)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using hn
    exact hn'.trans hb
  have hp := hK.positive t T hat (htd.trans hdT) hTb p x
  simp only [closedTangentDoobDualTest,adjointEvolution,ite_eq_right htd.ne,
    abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hnorm

end RicciFlow.VolumeDichotomy
