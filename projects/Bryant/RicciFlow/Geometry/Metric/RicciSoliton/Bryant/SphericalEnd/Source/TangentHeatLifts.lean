/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalWindowHeights
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WindowHeatLift

/-! # Simultaneous heat phases from the actual smooth steady blowdowns -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open scoped ENNReal NNReal Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)

/-- Genuine finite-window heat law for one common earlier height at every later
good time. Both later statements hold on the whole metric slice. -/
def HasHeatLiftsOn {U : Set ℝ} (G : MetricFlow.{v} U) (W : Set ℝ) (E : ℝ) : Prop :=
  ∃ Z : Set ℝ, Z ⊆ W ∩ U ∧ volume (W \ Z) = 0 ∧
    ∀ (a : U), (a : ℝ) ∈ Z → ∀ p : G.Slice a, ∃ b : G.Slice a → ℝ,
    LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) b ∧ b p = 0 ∧
    ∀ (t : U), (t : ℝ) ∈ Z → ∀ hat : a < t, ∀ q : G.Slice t,
    ∃ v : G.Slice t → ℝ, LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) v ∧ v q = 0 ∧
      let z := fun x => heatCircle (G.kernel a t hat.le x) b
      ‖z q‖ = Real.exp (-E * ((t : ℝ) - a)) ∧ ∀ x, z x = circlePhase (v x) * z q

include hI in
/-- Finite-window transfer for physical Lipschitz heights with the centered Gaussian row law.
The source may have singular points. -/
theorem hasHeatLiftsOn_of_centered_rows {E : ℝ} (b : I) (hb : (b : ℝ) < 0) (p : F.Slice b)
    {Q : MetricFlowPair.{v} (Iic (0 : ℝ))}
    (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)] (hT : F.IsTangentFlowAlong b p Q l)
    {T : ℝ} (h : 0 < T)
    (u : ∀ n (s : (F.rescaledPointedPair b p (l n)).times),
      (F.rescaledPointedPair b p (l n)).flow.Slice s → ℝ)
    (hu : ∀ n s, LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) (u n s))
    (hphase : ∀ (a t : ℝ) (hat : a < t) (k : ℕ → ℕ), StrictMono k →
      ∀ (ha : ∀ n, a ∈ (F.rescaledPointedPair b p (l (k n))).times)
        (ht : ∀ n, t ∈ (F.rescaledPointedPair b p (l (k n))).times)
        (o : ∀ n, (F.rescaledPointedPair b p (l (k n))).flow.Slice ⟨a, ha n⟩)
        (x : ∀ n, (F.rescaledPointedPair b p (l (k n))).flow.Slice ⟨t, ht n⟩),
      Tendsto (fun n => heatCircle ((F.rescaledPointedPair b p (l (k n))).flow.kernel
        ⟨a, ha n⟩ ⟨t, ht n⟩ hat.le (x n)) (fun y => u _ _ y - u _ _ (o n)) -
        (Real.exp (-E * (t - a)) : ℂ) * circlePhase
          (u _ _ (x n) - u _ _ (o n) + E * (t - a) / (l (k n) : ℝ))) atTop (𝓝 0)) :
    HasHeatLiftsOn Q.flow (Ioo (-T) 0) E := by
  classical
  have hi : Iic (b : ℝ) ⊆ I := fun _ hu => hI (hu.trans_lt hb)
  let P := fun n => actualBlowdownPair F b hi (l n) p T
  let R := Q.restrict (show Icc (-T) 0 ⊆ Iic 0 from fun _ hx => hx.2)
  let D : ObservableWindow P R := (observableWindow_of_tangent b hi p l hT h).some
  let L : ℝ≥0 := ⟨Real.sqrt E, Real.sqrt_nonneg E⟩
  let raw := fun n (s : (P n).times) => u n ⟨s, s.2.2⟩
  have hL (n s) : LipschitzWith L (raw n s) := hu n _
  let W := Ioo (-T) (0 : ℝ)
  let Z := W ∩ D.good ∩ Q.times
  have hsource (s : ℝ) (hs : s ∈ W) (n : ℕ) : s ∈ (P n).times := by
    refine ⟨⟨hs.1.le, hs.2.le⟩, ?_⟩
    change (s - -((l n : ℝ)^2 * (b : ℝ))) / (l n : ℝ)^2 ∈ I ∩ Iio (b : ℝ)
    have hh : (s - -((l n : ℝ)^2 * (b : ℝ))) / (l n : ℝ)^2 < b := by
      apply (div_lt_iff₀ (sq_scale_pos (c := l n))).mpr
      linarith only [hs.2]
    exact ⟨hi hh.le, hh⟩
  let atTime (s : Q.times) (hs : (s : ℝ) ∈ Z) : D.Time :=
    ⟨s, hs.1.2, hsource s hs.1.1, ⟨⟨hs.1.1.1.le, hs.1.1.2.le⟩, s.2⟩⟩
  let r := fun s t => Real.exp (-E * (t - s))
  let d := fun n s t => E * (t - s) / (l n : ℝ)
  have hrow (a t : D.Time) (hat : a.val < t.val) (k : ℕ → ℕ) (hk : StrictMono k)
      (o : ∀ n, (P (k n)).flow.Slice (a.source _)) (x : ∀ n, (P (k n)).flow.Slice (t.source _)) :
      Tendsto (fun n => heatCircle ((P (k n)).flow.kernel (a.source _) (t.source _) hat.le (x n))
        (fun y => raw _ _ y - raw _ _ (o n)) - (r a.val t.val : ℂ) *
        circlePhase (raw _ _ (x n) - raw _ _ (o n) + d (k n) a.val t.val)) atTop (𝓝 0) :=
    hphase a.val t.val hat k hk (fun _ => _) (fun _ => _) o x
  refine ⟨Z, (fun _ hx => ⟨hx.1.1, hx.2⟩), ?_, ?_⟩
  · apply measure_mono_null (t := (Icc (-T) 0 \ D.good) ∪ (Iic 0 \ Q.times))
      (fun s hs => ?_) (measure_union_null D.exceptional_null Q.null_compl)
    by_cases hg : s ∈ D.good
    · exact Or.inr ⟨hs.1.2.le, fun hq => hs.2 ⟨⟨hs.1, hg⟩, hq⟩⟩
    · exact Or.inl ⟨⟨hs.1.1.le, hs.1.2.le⟩, hg⟩
  · intro a ha p₀
    obtain ⟨u, hu, hz, hu'⟩ := D.exists_simultaneous_heat_lifts raw hL r
      (fun _ _ _ => (Real.exp_pos _).le) d hrow (atTime a ha) p₀
    exact ⟨u, hu, hz, fun t ht hat q => hu' (atTime t ht) hat q⟩

theorem hasHeatLiftsOn_of_smooth_tangent (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) (fun _ => riemannianEDistOf g)
      (ContMDiff I₄ 𝓘(ℝ) ∞) (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : 0 < E) (hen : ∀ x, hamiltonEnergy g f x = E)
    (b : I) (hb : (b : ℝ) < 0) (p : F.Slice b) {Q : MetricFlowPair.{v} (Iic (0 : ℝ))}
    (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0))
    (hT : F.IsTangentFlowAlong b p Q l) {T : ℝ} (h : 0 < T) :
    HasHeatLiftsOn Q.flow (Ioo (-T) 0) E := by
  classical
  let u := fun n (s : (F.rescaledPointedPair b p (l n)).times) (x : _) =>
    (l n : ℝ) * f (steadyPoint e b p (l n) s x)
  have hu (n s) : LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) (u n s) :=
    lipschitzWith_rescaled_steady_potential F e hI b p _ S he.distance hE hen hb.le s
  apply hasHeatLiftsOn_of_centered_rows F hI b hb p l hT h u hu
  intro a t hat k hk ha ht o x
  let : ∀ n, NeZero ((l ∘ k) n) := fun n => inferInstanceAs (NeZero (l (k n)))
  have hh := S.tendsto_rescaled_pointed_centered_phase F e hI b p he hen hb.le (l ∘ k)
    (hl.comp hk.tendsto_atTop) hat ha ht o x 1
  apply hh.congr
  intro n
  rw [heatCircle_eq_integral _ ((hu _ _).continuous.measurable.sub_const _)]
  simp only [u, circlePhase, one_mul, one_pow, neg_mul, Function.comp_apply]

end BryantBlueprint.SphericalEnd
