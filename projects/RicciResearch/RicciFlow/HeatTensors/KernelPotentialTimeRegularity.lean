/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPotentialTimeChart
import RicciFlow.Analysis.Elliptic.ReferenceWeightedSolution
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! Joint regularity of the original normalized potential in both heat times,
source coordinates, and the target, including relative outer-endpoint regularity.
The coefficient collar is used only to extend the equation's data. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ r ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun t => (g t).inner y V V) r)

/-- At every valid base parameter, the original potential is jointly smooth
in the two times and source coordinates in every Sobolev norm of the fixed
base metric. At outer endpoints this is relative to the original slab. -/
theorem kernelPotentialTimeChart_contDiffWithinAt_Hs (p : M) (v : E)
    (q₀ : (ℝ × ℝ) × E)
    (hq₀ : q₀ ∈ {st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
      (extChartAt I p).target) (k : ℕ) :
    ContDiffWithinAt ℝ ∞ (fun q => smoothScalarToHs (g q₀.1.1) (k : ℝ)
      (kernelPotentialTimeChart hK hg hSR p v q))
      ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) q₀ := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, L, heG, hG, hL, heL⟩ := hK.classicalCore.exists_collar
    (hq₀.1.1.trans (hq₀.1.2.1.le.trans hq₀.1.2.2)) hg
  let hLK := hL.isEvolvingHeatKernel hG
  let S : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ (extChartAt I p).target
  let U : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a-ε < st.1 ∧ st.1 < st.2 ∧ st.2 < b+ε} ×ˢ (extChartAt I p).target
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))).prod (isOpen_extChartAt_target p)
  have hSU : S ⊆ U := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], hq.1.2.1, by linarith [hq.1.2.2]⟩, hq.2⟩
  have htime (q : (ℝ × ℝ) × E) (hq : q ∈ S) : q.1.1 ∈ Icc a b :=
    ⟨hq.1.1, hq.1.2.1.le.trans hq.1.2.2⟩
  have hvalues (q : (ℝ × ℝ) × E) (hq : q ∈ S) (x y : M) :
      L x q.1.2 y q.1.1 = K x q.1.2 y q.1.1 :=
    heL (x := ((q.1.2,x),(q.1.1,y))) hq.1
  have hfEq (q : (ℝ × ℝ) × E) (hq : q ∈ S) :
      kernelLogWeightTimeChart hLK p q = kernelLogWeightTimeChart hK p q := by
    rw [kernelLogWeightTimeChart_eq hLK p q
      ⟨(hSU hq).1.1.le, (hSU hq).1.2.1, (hSU hq).1.2.2.le⟩,
      kernelLogWeightTimeChart_eq hK p q hq.1]
    ext y
    change -Real.log (L _ q.1.2 y q.1.1) = -Real.log (K _ q.1.2 y q.1.1)
    rw [hvalues q hq]
  have hbEq (q : (ℝ × ℝ) × E) (hq : q ∈ S) :
      kernelScoreTimeChart hLK p v q = kernelScoreTimeChart hK p v q := by
    ext y
    rw [kernelScoreTimeChart_apply hLK p v q
      ⟨(hSU hq).1.1.le, (hSU hq).1.2.1, (hSU hq).1.2.2.le⟩,
      kernelScoreTimeChart_apply hK p v q hq.1]
    unfold kernelScore manifoldDensityScore
    congr 2
    funext x
    exact congrArg Real.log (hvalues q hq x y)
  have hm : (∫ y, expNegDensity (kernelLogWeightTimeChart hLK p q₀) y
      ∂riemannianVolumeMeasure I M (G q₀.1.1)) = 1 := by
    rw [hfEq q₀ hq₀, heG (htime q₀ hq₀), kernelLogWeightTimeChart_eq hK p q₀ hq₀.1,
      ← kernelDensity_eq_expNeg]
    exact kernelDensity_mass hK hq₀.1.1 hq₀.1.2.1 hq₀.1.2.2 _
  have hP : ∀ u : H1Compl (G q₀.1.1),
      weightedMean (G q₀.1.1) (expNegDensity (kernelLogWeightTimeChart hLK p q₀)) u = 0 →
      weightedL2Form (G q₀.1.1) (expNegDensity (kernelLogWeightTimeChart hLK p q₀)) u u ≤
        (2 * (q₀.1.2 - q₀.1.1)) *
          weightedDirichletForm (G q₀.1.1)
            (expNegDensity (kernelLogWeightTimeChart hLK p q₀)) u u := by
    rw [hfEq q₀ hq₀, heG (htime q₀ hq₀), kernelLogWeightTimeChart_eq hK p q₀ hq₀.1,
      ← kernelDensity_eq_expNeg]
    exact kernelDensity_poincare_H1 hK hq₀.1.1 hq₀.1.2.1 hq₀.1.2.2 hg
      (fun r hr => hSR r ⟨lt_of_le_of_lt hq₀.1.1 hr.1, lt_of_lt_of_le hr.2 hq₀.1.2.2⟩) _
  have h := contDiffWithinAt_smoothScalarToHs_of_weightedPoisson G isOpen_Ioo
    (hG.contMDiffOn.mono (by intro z hz; exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩))
    hU hSU (fun q => q.1.1) (contDiff_fst.comp contDiff_fst).contDiffOn
    (fun q hq => ⟨hq.1.1, hq.1.2.1.trans hq.1.2.2⟩)
    (kernelLogWeightTimeChart hLK p) (kernelScoreTimeChart hLK p v)
    (kernelPotentialTimeChart hK hg hSR p v)
    (kernelLogWeightTimeChart_contMDiffOn hLK p) (kernelScoreTimeChart_contMDiffOn hLK p v)
    (by
      intro q hq
      rw [heG (htime q hq), hfEq q hq, hbEq q hq]
      exact kernelPotentialTimeChart_equation hK hg hSR p v q hq.1)
    hq₀ hm (by linarith [hq₀.1.2.1] : 0 ≤ 2 * (q₀.1.2-q₀.1.1)) hP k
  rw [heG (htime q₀ hq₀)] at h
  let Jk : TensorHs (g q₀.1.1) 0 0 ((k+2 : ℕ) : ℝ) →L[ℝ] TensorHs (g q₀.1.1) 0 0 (k : ℝ) :=
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
  apply (Jk.contDiff.contDiffAt.comp_contDiffWithinAt q₀ h).congr
  · intro q _
    exact (tensorHsInclusion_smoothScalarToHs (g q₀.1.1) _ _).symm
  · exact (tensorHsInclusion_smoothScalarToHs (g q₀.1.1) _ _).symm

/-- All mixed derivatives of the original normalized potential in the two
times, source coordinates, and target exist on the full positive-gap domain,
with relative smoothness at its outer time endpoints. -/
theorem kernelPotentialTimeChart_contMDiffOn (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × E) × M => kernelPotentialTimeChart hK hg hSR p v z.1 z.2)
      (({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) ×ˢ univ) := by
  intro z hz
  exact contMDiffWithinAt_uncurry_of_smoothScalarToHs (g z.1.1.1) _ _ z.1 z.2
    (kernelPotentialTimeChart_contDiffWithinAt_Hs hK hg hSR p v z.1 hz.1)

end RicciFlow.HeatTensors
