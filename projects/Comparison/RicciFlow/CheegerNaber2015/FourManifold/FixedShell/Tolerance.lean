/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Cartesian

/-! A finite tolerance for marked Cartesian C¹ shells under the original two volume ratios. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "E" => Coordinates 4

/-- For arbitrary compact interior radii the pinching threshold is uniform over the
original manifolds. The Ricci comparison parameter can be any nonnegative number below
that threshold. All the controls use the same spherical quotient and the same map. -/
theorem exists_C1_roundShell_tolerance_of_fixed_window {v a u ε : ℝ} (hv : 0 < v)
    (ha : 0 < a) (hau : a ≤ u) (hu : u < 4) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M]
      [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g)
      (p : M) (κ : ℝ), 0 ≤ κ → κ ≤ δ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*κ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g κ p 4 - logVolumeRatio g κ p (1/4)| ≤ δ →
      ∃ Q : RoundSphereQuotient.{0,0} E 3, ∃ e : PartialDiffeomorph J (𝓡 4)
        (positiveRadius × Q.Q) M ∞, IsMarkedC1RoundShellApproximation Q g p a u ε e := by
  classical
  by_contra! hbad
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd₁ i : d i ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M top ch sm sep sepT sig conn g hg p κ hκ hκ' hRic hvol hdrop hfail using
    fun i => hbad (d i) (hd i) (hd₁ i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace E (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 4) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  have hκ₀ := squeeze_zero hκ hκ' hd₀
  have hpin : Tendsto (fun i => logVolumeRatio (g i) (κ i) (p i) 4 -
      logVolumeRatio (g i) (κ i) (p i) (1/4)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa only [Real.norm_eq_abs] using hdrop i) hd₀
  have hlow : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    apply Eventually.of_forall
    intro i
    simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) 3
      (fun z => by linarith [hRic i z,hκ' i,hd₁ i])
  obtain ⟨φ,hφ,Y,dY,pr,b,H⟩ := exists_pointed_limit_of_eventual_ricci_lower M g hg p
    (q := 1) zero_le_one hlow
  obtain ⟨τ,hτ,⟨C⟩⟩ := H.exists_expandingPointedComparisons
  let f := φ ∘ τ
  have hf : StrictMono f := hφ.comp hτ
  obtain ⟨R⟩ := nonempty_roundRadialModel_of_fixed_window (fun i => g (f i)) (fun i => hg _)
    (fun i => p (f i)) (fun i => hκ _) (hκ₀.comp hf.tendsto_atTop) (fun i => hRic _) hv
    (fun i => hvol _) (hpin.comp hf.tendsto_atTop) b C.toPointed
  obtain ⟨σ,_,e,he⟩ := exists_cartesian_roundShell_subsequence_of_fixed_window
    (fun i => g (f i)) (fun i => hg _) (fun i => p (f i)) (fun i => hκ _)
    (hκ₀.comp hf.tendsto_atTop) (fun i => hRic _) hv (fun i => hvol _)
    (hpin.comp hf.tendsto_atTop) b R ha hau hu C
  obtain ⟨i,hi⟩ := (he ε hε).exists
  exact hfail (f (σ i)) R.quotient (e i) hi

end DifferentialGeometry.FourManifold
