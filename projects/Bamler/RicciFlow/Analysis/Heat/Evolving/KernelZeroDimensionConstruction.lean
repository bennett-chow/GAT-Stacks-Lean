/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelZeroDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The full constant-one heat kernel in dimension zero

On a preconnected zero-dimensional carrier, spatial functions are constant and
canonical volume at a point is unit Dirac. All fifteen full kernel fields hold
for the original metric family, with no temporal regularity or time-order premise.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constant-one density satisfies the full original kernel contract in
preconnected dimension zero, for any original metric family and time endpoints. -/
theorem isEvolvingHeatKernel_one_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    IsEvolvingHeatKernel g a b (fun _ _ _ _ => 1) := by
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  let : IsEmpty (Fin (Module.finrank ℝ E)) := hn ▸ inferInstance
  have hvolume (t : ℝ) (x : M) : sliceVolume g t = Measure.dirac x :=
    riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero hn (g t) x
  have hintegral (t : ℝ) (φ : M → ℝ) (x : M) :
      (∫ y, φ y ∂sliceVolume g t) = φ x := by
    rw [hvolume t x, integral_dirac]
  have hspatial (φ : M → ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := by
    intro x
    exact contMDiffAt_const.congr_of_eventuallyEq
      (Eventually.of_forall fun y => congrArg φ (Subsingleton.elim y x))
  have hlap (t : ℝ) (φ : M → ℝ) (x : M) : sliceLaplacian g t φ x = 0 :=
    (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t)
      (Eventually.of_forall fun y => congrArg φ (Subsingleton.elim y x))).1
  have hrate (t : ℝ) (x : M) : volumeRateWithin g a b t x = 0 := by
    simp only [volumeRateWithin, Matrix.trace_eq_zero_of_isEmpty, mul_zero]
  have hevolution (s t : ℝ) (φ : M → ℝ) (x : M) :
      kernelEvolution g (fun _ _ _ _ => 1) s φ t x = φ x := by
    simp only [kernelEvolution, one_mul, hintegral s φ x, ite_self]
  have hsolution (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ) :
      IsHeatSolution g s b φ (fun _ => φ) := by
    refine ⟨(hφ.comp continuous_snd).continuousOn,
      fun _ _ => (hspatial φ).of_le (by simp), ?_, fun _ => rfl⟩
    intro t _ x
    rw [hlap]
    exact hasDerivAt_const t (φ x)
  have hunique (s : ℝ) (φ : M → ℝ) (u : ℝ → M → ℝ)
      (hu : IsHeatSolution g s b φ u) (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
      u t x = φ x := by
    have hc : ContinuousOn (fun r => u r x) (Icc s b) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, mem_univ x⟩)
    have hd (r : ℝ) (hr : r ∈ interior (Icc s b)) :
        HasDerivWithinAt (fun r => u r x) 0 (interior (Icc s b)) r := by
      have he := hu.equation r (by simpa only [interior_Icc] using hr) x
      rw [hlap] at he
      exact he.hasDerivWithinAt
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s b) hc hd
      (fun _ _ => le_rfl)
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s b) hc hd
      (fun _ _ => le_rfl)
    have hs : s ∈ Icc s b := ⟨le_rfl, ht.1.trans ht.2⟩
    exact (le_antisymm (ha hs ht ht.1) (hm hs ht ht.1)).trans (hu.initial x)
  refine {
    smooth := ?_
    positive := ?_
    forward := ?_
    adjoint := ?_
    integrableEarlier := ?_
    integrableLater := ?_
    mass := ?_
    composition := ?_
    solvesContinuousData := ?_
    uniqueContinuousData := ?_
    smoothPositiveTimeData := ?_
    uniformInitial := ?_
    smoothInitial := ?_
    weakEarlier := ?_
    weakLater := ?_ }
  · intro p _
    exact ⟨univ, univ_mem, fun _ => 1, contMDiffOn_const, fun _ _ => rfl⟩
  · intro s t has hst htb x y
    exact zero_lt_one
  · intro s t has hst htb x y
    rw [hlap]
    exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · intro s t has hst htb x y
    rw [hlap, hrate]
    simpa only [neg_zero, zero_mul, sub_zero] using
      (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt (s := Icc a t)
  · intro s t has hst htb x φ hφ
    simp only [one_mul, hvolume s x]
    exact integrable_dirac (by simp)
  · intro s t has hst htb y φ hφ
    simp only [one_mul, hvolume t y]
    exact integrable_dirac (by simp)
  · intro s t has hst htb x
    exact hintegral s (fun _ => 1) x
  · intro s r t has hsr hrt htb x y
    simp only [one_mul, hintegral r (fun _ => 1) x]
  · intro s hs φ hφ
    have he : kernelEvolution g (fun _ _ _ _ => 1) s φ = fun _ => φ :=
      funext fun t => funext fun x => hevolution s t φ x
    rw [he]
    exact hsolution s φ hφ
  · intro s hs φ hφ u hu t ht x
    rw [hevolution]
    exact hunique s φ u hu t ht x
  · intro s hs φ hφ
    change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M =>
      kernelEvolution g (fun _ _ _ _ => 1) s φ p.1 p.2) _
    simp only [hevolution]
    exact ((hspatial φ).comp contMDiff_snd).contMDiffOn
  · intro s hs φ hφ
    simp only [hevolution]
    intro U hU
    exact Eventually.of_forall fun t x => refl_mem_uniformity hU
  · intro s hs φ hφ
    change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M =>
      kernelEvolution g (fun _ _ _ _ => 1) s φ p.1 p.2) _
    simp only [hevolution]
    exact ((hspatial φ).comp contMDiff_snd).contMDiffOn
  · intro t ht x φ hφ
    simp only [one_mul, hintegral _ φ x]
    exact tendsto_const_nhds
  · intro s hs y φ hφ
    simp only [one_mul, hintegral _ φ y]
    exact tendsto_const_nhds

end RicciFlow.Analysis.Heat.Evolving
