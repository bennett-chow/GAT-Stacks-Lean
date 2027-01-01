/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterAnchoredStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupAnchoredParabolic

/-! # Simultaneous parabolic tracking at an actual heat-center stage -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩



/-- The same fixed spatial comparison follows both physical Ricci flows on a buffered
clock interval, at every derivative order up to the prescribed order. Both sides of
the comparison contain the indicated balls, and the steady side also contains K.
Radii and times in this predicate are expressed in first-blowup units. -/
def AnchoredBlowdownStage.TracksPhysicalCurvature {t : ℕ → Ico 0 S.endTime}
    {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    {x₀ : M} {b : P.times} {q : P.flow.Slice b} {d : ℝ≥0} {hd : 0 < (d : ℝ)}
    {u T ε : ℝ} {order : ℕ}
    (A : AnchoredBlowdownStage (g := g) hdom t p l x₀ b q d hd u T ε order) (K : Set M) : Prop :=
  letI := H.connected
  let Ψ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
  let c := (d : ℝ)^2
  let rad := (A.radius + T)/(d : ℝ)
  let good := fun z (y : M) => ∀ v ∈ Icc ((b : ℝ)-T/c) ((b : ℝ)-ε/c), ∀ j ≤ order,
    |curvDerivNorm j (A.slab.metric A.stage v) z -
      curvDerivNorm j g (Ψ v ((Ψ A.slice).symm y))| < ε * (min 1 (d : ℝ))^(order+2)
  (∀ z ∈ riemannianClosedBallOf (A.slab.metric A.stage A.slice) A.mark rad,
    z ∈ A.comparison.source ∧ good z (A.comparison z)) ∧
    (∀ y ∈ K ∪ riemannianClosedBallOf g x₀ rad,
      y ∈ A.comparison.target ∧ good (A.comparison.symm y) y)

set_option maxHeartbeats 950000 in
-- The marked earlier probability is transported through the original support twice.
include H hB he in
/-- Prescribing the steady H-center at exact rescaled time minus one gives original
closed approximants carrying more than half their mass within a radius independent of
the blowdown scale. The physical anchor maps to that prescribed center itself. -/
theorem exists_observed_stage_at_heat_center
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (b : Iio (0 : ℝ)) (x : M) (d : ℝ≥0) (hd : 0 < (d : ℝ)) (hd₁ : (d : ℝ) ≤ 1)
    {H₀ : ℝ≥0} (hh : 0 < H₀) (T ε : ℝ) (hT : 0 < T) (hε : ε ∈ Ioo (0 : ℝ) 1) (order : ℕ)
    (K : Set M) (hK : IsCompact K) (O : Ico 0 S.endTime → S.Space → ℝ≥0 → Prop)
    (hsupply : ∀ a < (b : ℝ), HasObservedParabolicSlab hdom t p l ⟨b, hdom b.2⟩ (e b x) a O) :
    let c := (d : ℝ)^2
    let hi : Iio (b : ℝ) :=
      ⟨(b : ℝ) - 1 / c, sub_lt_self _ (div_pos zero_lt_one (sq_pos_of_pos hd))⟩
    let G := P.flow.restrict hdom
    ∀ z : G.Slice (pastSliceTime b hi), G.IsHCenter H₀ (pastSliceTime b hi) b hi.2.le (e b x) z →
    ∃ A : AnchoredBlowdownStage (g := g) hdom t p l ((e (pastSliceTime b hi)).symm z)
        ⟨b,hdom b.2⟩ (e b x) d hd (-1) T ε order,
      A.HasMajority hdom (2 * Real.sqrt (64*(H₀ : ℝ)) + 1) ∧
        A.TracksPhysicalCurvature H hdom K ∧
        O (A.slab.terminal A.stage) (A.slab.physicalPole A.stage) (l (A.slab.index A.stage)) := by
  intro c hi G z hz
  let r := Real.sqrt (64 * ((H₀ : ℝ) * ((b : ℝ) - hi)))
  let x₀ := (e (pastSliceTime b hi)).symm z
  let pt : P.times := ⟨b,hdom b.2⟩
  let q : P.flow.Slice pt := e b x
  have hpos : 0 < c := sq_pos_of_pos hd
  let lo := (b : ℝ) + (-1-ε)/c
  have hlo : lo < hi := by
    change (b : ℝ) + (-1-ε)/c < (b : ℝ) - 1/c
    rw [sub_eq_add_neg (b : ℝ),← neg_div]
    exact add_lt_add_right (div_lt_div_of_pos_right (sub_lt_self (-1 : ℝ) hε.1) hpos) _
  obtain ⟨w,hlw,hwh,hspecial⟩ := exists_prior_center_mass_interval he b x hi hh z hz hlo
  let a := min (w-2) ((b : ℝ)-T/c-2)
  have ha : a+1 ≤ w := by dsimp only [a]; linarith [min_le_left (w-2) ((b : ℝ)-T/c-2)]
  have hab : a < (b : ℝ) := (by linarith only [ha] : a < w) |>.trans (hwh.trans hi.2)
  obtain ⟨B,κ,hκ,hobs,s,hs,m,F,hmark,hF,hfixed,hmass₀,hjet,hpar⟩ :=
    H.exists_firstBlowup_observed_parabolic_approximation hB hdom e he t p l pt q O
      (hsupply a hab) ha hwh hi.2.le x₀
  let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ ht => hdom (ht.2.trans_lt b.2)
  have hsb := hs.2.trans hi.2
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (mul_pos (show 0 < (H₀ : ℝ) from hh) (sub_pos.mpr hi.2)))
  have hlim := hspecial ⟨s,hsb⟩ hs
  have hid := markedPast_ball_mass hdom he b x hW B.greatest s hsb x₀ r
  have hstrong := hfixed r hr (1/2) (hlim.trans_eq hid.symm)
  have hfraction : ENNReal.ofReal (1-ε/2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hε.2]) |>.mpr (by linarith [hε.1])
  obtain ⟨r₀,hr₀,hm⟩ := hmass₀ _ hfraction
  let R := (d : ℝ)*r₀
  have hR : 0 < R := mul_pos hd hr₀
  have hlarge := ((hl.comp (B.increasing.comp hκ).tendsto_atTop).eventually_ge_atTop
    (T / (d : ℝ)))
  have hdist := ENNReal.Tendsto.const_mul hF (Or.inr (ENNReal.coe_ne_top (r := d)))
  rw [mul_zero] at hdist
  let rad := (R+T)/(d : ℝ)
  have hrad₀ : 0 ≤ rad := div_nonneg (add_pos hR hT).le hd.le
  let δ := ε * (min 1 (d : ℝ))^(order+2)
  have hδ : 0 < δ := mul_pos hε.1 (pow_pos (lt_min zero_lt_one hd) _)
  have hlow : a+1 < (b : ℝ)-T/c := by
    dsimp only [a]
    linarith only [min_le_right (w-2) ((b : ℝ)-T/c-2)]
  have htime := hpar rad hrad₀ (K ∪ riemannianClosedBallOf g x₀ rad)
    (hK.union (H.complete.closedEBall_isCompact _ _)) _ _ hlow
    (show (b : ℝ)-ε/c < (pt : ℝ) from sub_lt_self _ (div_pos hε.1 hpos)) order δ hδ
  obtain ⟨n,hkeep,hmajor,hn,hmass,hbig,hjets,htracking⟩ := (hobs.and (hstrong.and
    ((hdist.eventually_lt_const (ENNReal.ofReal_pos.mpr hε.1)).and
      (hm.and (hlarge.and ((hjet c hpos (R+T) (add_pos hR hT).le order ε hε).and htime)))))).exists
  have ht₁ : -1-ε < c*((s : ℝ)-(b : ℝ)) := by
    have h' : (-1-ε)/c < (s : ℝ)-(b : ℝ) := by linarith only [hlw.trans hs.1]
    simpa only [mul_comm] using (div_lt_iff₀ hpos).mp h'
  have ht₂ : c*((s : ℝ)-(b : ℝ)) < -1 := by
    have h' : (s : ℝ)-(b : ℝ) < -1/c := by
      rw [neg_div]
      linarith only [show (s : ℝ) < (b : ℝ) - 1/c from hs.2]
    simpa only [mul_comm] using (lt_div_iff₀ hpos).mp h'
  let A : AnchoredBlowdownStage (g := g) hdom t p l x₀ pt q d hd (-1) T ε order :=
    {
    lower := a
    slab := B
    window := by dsimp only [a]; linarith [min_le_right (w-2) ((b : ℝ)-T/c-2)]
    stage := κ n
    product_large := by
      change T/(d : ℝ) ≤ (l (B.index (κ n)) : ℝ) at hbig
      exact (div_le_iff₀ hd).mp hbig |>.trans_eq (mul_comm _ _)
    slice := s
    slice_time := ⟨ht₁,ht₂⟩
    mark := m n
    comparison := F n
    comparison_mark := hmark n
    radius := R
    radius_pos := hR
    concentration := by
      have hrad := riemannianClosedBallOf_scaleMetric c hpos (B.metric (κ n) s) (m n) r₀
      dsimp only [c] at hrad
      rw [Real.sqrt_sq hd.le] at hrad
      rwa [hrad]
    control := hjets
    distance := hn }
  refine ⟨A,?_,htracking,hkeep⟩
  have hrid : (d : ℝ)*r = Real.sqrt (64*(H₀ : ℝ)) := by
    have hτ : (b : ℝ) - hi = 1/c := by change _ - (_ - 1/c) = _; ring
    dsimp only [r]
    rw [hτ,← mul_assoc,mul_one_div,Real.sqrt_div (by positivity),Real.sqrt_sq hd.le]
    field_simp
  have hrad := riemannianClosedBallOf_scaleMetric c hpos (B.metric (κ n) s) (m n) (2*r+1)
  dsimp only [c] at hrad
  rw [Real.sqrt_sq hd.le] at hrad
  rw [← hrad] at hmajor
  apply hmajor.trans_le (measure_mono _)
  intro y hy
  exact hy.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrid,hd₁] :
    (d : ℝ)*(2*r+1) ≤ 2*Real.sqrt (64*(H₀ : ℝ))+1))

include H hB he in
/-- Actual parabolic heat-center stages at every fixed scale. -/
theorem exists_parabolic_stage_at_heat_center
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : Iio (0 : ℝ)) (x : M) (d : ℝ≥0) (hd : 0 < (d : ℝ)) (hd₁ : (d : ℝ) ≤ 1)
    {H₀ : ℝ≥0} (hh : 0 < H₀) (T ε : ℝ) (hT : 0 < T) (hε : ε ∈ Ioo (0 : ℝ) 1) (order : ℕ)
    (K : Set M) (hK : IsCompact K) :
    let c := (d : ℝ)^2
    let hi : Iio (b : ℝ) :=
      ⟨(b : ℝ) - 1 / c, sub_lt_self _ (div_pos zero_lt_one (sq_pos_of_pos hd))⟩
    let G := P.flow.restrict hdom
    ∀ z : G.Slice (pastSliceTime b hi), G.IsHCenter H₀ (pastSliceTime b hi) b hi.2.le (e b x) z →
    ∃ A : AnchoredBlowdownStage (g := g) hdom t p l ((e (pastSliceTime b hi)).symm z)
        ⟨b,hdom b.2⟩ (e b x) d hd (-1) T ε order,
      A.HasMajority hdom (2 * Real.sqrt (64*(H₀ : ℝ)) + 1) ∧
        A.TracksPhysicalCurvature H hdom K := by
  have hsupply (a : ℝ) (ha : a < (b : ℝ)) :=
    H.hasObservedParabolicSlab_true hB hdom e he t p l hc ⟨b,hdom b.2⟩ (e b x) ha
  intro c hi G z hz
  obtain ⟨A,hm,hp,_⟩ := H.exists_observed_stage_at_heat_center hB hdom e he t p l hl b x
    d hd hd₁ hh T ε hT hε order K hK _ hsupply z hz
  exact ⟨A,hm,hp⟩

end BryantBlueprint.SmoothCylindricalModel
