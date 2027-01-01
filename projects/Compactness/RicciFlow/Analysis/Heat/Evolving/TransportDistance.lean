/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction
import RicciFlow.Analysis.Heat.Evolving.KernelMixtureComposition
/-!
# Mixed-time conjugate-kernel transport distance

The distance uses the actual probabilities of a single supplied kernel. Compactness
makes the Wasserstein distance finite; taking its real value loses no information.
Backward monotonicity is derived from the actual kernel semigroup and contraction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual finite transport distance between two possibly different future poles. -/
def conjugateKernelDistance
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t u : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hsu : s ≤ u) (hub : u ≤ b) (x y : M) : ℝ :=
  (riemannianWassersteinOne (g s)
    (conjugateKernelProbability g K hK has hst htb x)
    (conjugateKernelProbability g K hK has hsu hub y)).toReal

theorem ofReal_conjugateKernelDistance
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t u : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hsu : s ≤ u) (hub : u ≤ b) (x y : M) :
    ENNReal.ofReal (conjugateKernelDistance g K hK has hst htb hsu hub x y) =
      riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K hK has hst htb x)
        (conjugateKernelProbability g K hK has hsu hub y) := by
  exact ENNReal.ofReal_toReal (riemannianWassersteinOne_ne_top _ _ _)

theorem conjugateKernelDistance_nonneg
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t u : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hsu : s ≤ u) (hub : u ≤ b) (x y : M) :
    0 ≤ conjugateKernelDistance g K hK has hst htb hsu hub x y :=
  ENNReal.toReal_nonneg

theorem conjugateKernelDistance_comm
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t u : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hsu : s ≤ u) (hub : u ≤ b) (x y : M) :
    conjugateKernelDistance g K hK has hst htb hsu hub x y =
      conjugateKernelDistance g K hK has hsu hub hst htb y x := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  exact congrArg ENNReal.toReal (ProbabilityMeasure.wassersteinOne_comm _ _)

theorem conjugateKernelDistance_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelDistance g K hK has hst htb hst htb x x = 0 := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  change (ProbabilityMeasure.wassersteinOne _ _).toReal = 0
  rw [ProbabilityMeasure.wassersteinOne_self, ENNReal.toReal_zero]

theorem conjugateKernelDistance_triangle
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t u v : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hsu : s ≤ u) (hub : u ≤ b)
    (hsv : s ≤ v) (hvb : v ≤ b) (x y z : M) :
    conjugateKernelDistance g K hK has hst htb hsv hvb x z ≤
      conjugateKernelDistance g K hK has hst htb hsu hub x y +
        conjugateKernelDistance g K hK has hsu hub hsv hvb y z := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_toReal_triangle _ _ _

omit [PreconnectedSpace M] in
theorem conjugateKernelProbability_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelProbability g K hK hat le_rfl htb x =
      (Measure.dirac x).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_conjugateKernelProbability, conjugateKernelMeasure_self,
    Measure.coe_toProbabilityMeasure]

theorem conjugateKernelDistance_same_time
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htb : t ≤ b) (x y : M) :
    conjugateKernelDistance g K hK hat le_rfl htb le_rfl htb x y =
      (riemannianEDistOf (g t) x y).toReal := by
  simp only [conjugateKernelDistance, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac]

theorem IsEvolvingHeatKernel.conjugateKernelDistance_mono [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t u : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (hru : r ≤ u) (hub : u ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun w => (g w).inner y V V) q)
    (x y : M) :
    conjugateKernelDistance g K hK has (hsr.trans hrt) htb (hsr.trans hru) hub x y ≤
      conjugateKernelDistance g K hK (has.trans hsr) hrt htb hru hub x y := by
  have hc := hK.wassersteinOne_mixture_le hg has hsr (hrt.trans htb) hSR
    (conjugateKernelProbability g K hK (has.trans hsr) hrt htb x)
    (conjugateKernelProbability g K hK (has.trans hsr) hru hub y)
  rw [hK.conjugateKernelMixture_conjugate has hsr hrt htb x,
    hK.conjugateKernelMixture_conjugate has hsr hru hub y] at hc
  exact ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _) hc

end RicciFlow.Analysis.Heat.Evolving
