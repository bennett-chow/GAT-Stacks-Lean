/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.L1PoincareTime
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Poincare for the actual radial-coordinate pairing

Bamler III `eq_nabq_nabyi_computation`: actual Ricci evolution supplies the
super-Ricci input, while the pairing stays on its original closed time band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute radial pairing is time integrable and bounded by its first
gradient moment plus its absolute mean, on the original epsilon band. -/
theorem IsStrongSplittingMap.almostRadial_pairing_l1_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) (hr : 0 < r) (i : Fin k) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let P := fun t x => (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)
    let F := fun t => ∫ x, |P t x| ∂ν t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        Real.sqrt (Real.pi * (r ^ 2 / ε)) *
          (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
            ∫ x, Real.sqrt (normGradSqFun (g t) (P t) x) ∂ν t) +
        ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), |∫ x, P t x ∂ν t| := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let P := fun t x => (g t).inner x
    (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
    (gradientFun (g t) (y i t) x)
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans_lt horder.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (fun t ht => ⟨(hbefore ht).1, (hbefore ht).2.le.trans hTb⟩) Subset.rfl)
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Icc s d ×ˢ univ) :=
    gradient_pairing_contMDiffOn_family g hm _ _
      (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p) (hys i)
  have hSR (t : ℝ) (ht : t ∈ Ioo s T) (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (g t) x V V ≤ deriv (fun q => (g q).inner x V V) t := by
    have hh := metricDerivAt S hS ⟨t, hflow ⟨hstart.trans_lt ht.1, ht.2⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 V V)) t at hh
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hb := moving_l1_poincare_integrable_and_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb P hP hSR p
  have he : T - s = r ^ 2 / ε := by dsimp only [s, splittingStart]; ring
  simpa only [he] using hb

end RicciFlow.Bamler.Structure
