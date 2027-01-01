/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCurvatureInput
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedChart
import RicciFlow.Geometry.Metric.EuclideanDistance
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Global physical distances of a translated compact level -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
namespace BryantBlueprint.SteadyTranslation
variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- For a compact link all intrinsic closed balls of its product with the
Euclidean axis are compact. No completeness of an ambient limit is required. -/
theorem isCompact_axial_product_ball (h : SmoothRiemannianMetric J N) (p : ℝ × N) (A : ℝ) :
    IsCompact (riemannianClosedBallOf ((euclideanMetric (E := ℝ)).prod h) p A) := by
  apply ((ProperSpace.isCompact_closedBall p.1 (max A 0)).prod
    (isCompact_univ : IsCompact (univ : Set N))).of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  intro x hx
  refine ⟨?_,mem_univ _⟩
  have hh := (riemannianEDistOf_fst_le_prod (euclideanMetric (E := ℝ)) h p x).trans hx
  rw [RicciFlow.Geometry.riemannianEDistOf_euclideanMetric] at hh
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal'] at ht
  change dist x.1 p.1 ≤ max A 0
  rw [dist_comm, dist_edist]
  exact ht

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [J.Boundaryless] [ConnectedSpace N]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

omit [CompactSpace N] in
/-- The calibrated canonical translations of a compact exact level admit
global charts whose metric quadratic forms converge uniformly on each compact set
to the product of the Euclidean axial metric and the limiting link metric. -/
theorem exists_calibrated_charts_of_compact_level {α : ℝ} (hα : 0 < α)
    (h : SmoothRiemannianMetric J N)
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (hinj : ∀ n, Injective (i n))
    (himm : ∀ n z, Injective (mfderiv J I (i n) z)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (hreg : ∀ n z, gradFun g f (i n z) ≠ 0)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = α ^ 2)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ z,
      curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v) :
    let g' := (euclideanMetric (E := ℝ)).prod h
    ∃ φ : ℕ → PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × N) M ∞,
      (∀ n, (φ n).source = univ) ∧
      (∀ n (q : ℝ × N), φ n q = Φ (q.1 / (α * d n)) (i n q.2)) ∧
      ∀ V : Set (ℝ × N), IsCompact V → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop,
        V ⊆ (φ n).source ∧ ∀ x ∈ V, ∀ v : TangentSpace (𝓘(ℝ).prod J) x,
          let w := mfderiv (𝓘(ℝ).prod J) I (φ n) x v
          g'.inner x v v ≤ L^2 * (scaleMetric ((d n)^2) (sq_pos_of_pos (hd n)) g).inner
            (φ n x) w w ∧ (scaleMetric ((d n)^2) (sq_pos_of_pos (hd n)) g).inner (φ n x) w w ≤
              L^2 * g'.inner x v v := by
  classical
  let K := (Module.finrank ℝ E : ℝ) * C
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC
  have hs := calibrated_central_unit_speed g f hα i d hd hzero C
    (hRm.mono fun n hn z => by
      simpa only [zero_div,canonicalMetricFamily_zero] using hn 0 ⟨by linarith,hT.le⟩ z) hE
  have hRic : ∀ᶠ n in atTop, ∀ z, ∀ q ∈ Icc (-(T / (d n) ^ 2)) (T / (d n) ^ 2),
      ∀ V : TangentSpace I (i n z), |ricciTensor (G q) (i n z) V V| ≤
        (K * (d n) ^ 2) * (G q).inner (i n z) V V := by
    filter_upwards [hRm] with n hn
    intro z q hq v
    have hd' := sq_pos_of_pos (hd n)
    have ht : q * (d n) ^ 2 ∈ Icc (-T) T := by
      obtain ⟨hlo,hhi⟩ := hq
      rw [← neg_div] at hlo
      exact ⟨(div_le_iff₀ hd').mp hlo,(le_div_iff₀ hd').mp hhi⟩
    have hh := hn _ ht z
    rw [mul_div_cancel_right₀ _ hd'.ne'] at hh
    exact (original_trace_bounds_of_scaled_curvature (G q) (hd n) (i n z) hh).2 v
  have hquad := translated_quadratic_comparison_calibrated g f hc hsol hα h i hi c hlevel d hd hzero
    hT hK hRic hlink hs
  choose φ hsrc heq using fun n => exists_translated_level_chart g f hc hsol (i n) (hi n) (himm n)
    (hlevel n) (hreg n) hdim (hinj n) (mul_pos hα (hd n))
  let g' := (euclideanMetric (E := ℝ)).prod h
  have hb (V : Set (ℝ × N)) (hV : IsCompact V) (L : ℝ) (hL : 1 < L) :
      ∀ᶠ n in atTop, V ⊆ (φ n).source ∧ ∀ x ∈ V, ∀ v : TangentSpace (𝓘(ℝ).prod J) x,
        let W := mfderiv (𝓘(ℝ).prod J) I (φ n) x v
        g'.inner x v v ≤ L^2 * (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g).inner
          (φ n x) W W ∧ (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g).inner (φ n x) W W ≤
            L^2 * g'.inner x v v := by
    obtain ⟨A,hA⟩ := hV.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
    filter_upwards [hquad (max A 0) (le_max_right _ _) L hL] with n hn
    refine ⟨(hsrc n) ▸ subset_univ _,?_⟩
    rintro ⟨s,z⟩ hsz ⟨a,v⟩
    have hsA : |s| ≤ max A 0 := (hA _ hsz).trans (le_max_left _ _)
    have hh := hn s hsA z a v
    have he : ((φ n).toPartialEquiv : ℝ × N → M) = (fun q => Φ (q.1 / (α * d n)) (i n q.2)) :=
      funext (heq n)
    let Q (e : ℝ × N → M) :=
      let W := mfderiv (𝓘(ℝ).prod J) I e (s,z) (a,v)
      (d n) ^ 2 * g.inner (e (s,z)) W W
    change g'.inner (s,z) (a,v) (a,v) ≤ L^2 * Q (φ n) ∧
      Q (φ n) ≤ L^2 * g'.inner (s,z) (a,v) (a,v)
    rw [congrArg Q he]
    exact hh
  exact ⟨φ,hsrc,heq,hb⟩

/-- Entire ambient scaled distances tend to the distances of the whole product
from smooth injective regular level sections, uniform convergence of their
first fundamental forms, and finite zeroth-curvature control on their central
worldlines. No estimates are imposed away from the central sections. -/
theorem calibrated_physical_distances_of_compact_level {α : ℝ} (hα : 0 < α)
    (h : SmoothRiemannianMetric J N)
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (hinj : ∀ n, Injective (i n))
    (himm : ∀ n z, Injective (mfderiv J I (i n) z)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (hreg : ∀ n z, gradFun g f (i n z) ≠ 0)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = α ^ 2)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ z,
      curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v) :
    let ψ := fun n (q : ℝ × N) => Φ (q.1 / (α * d n)) (i n q.2)
    ∀ x y : ℝ × N, Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g) (ψ n x) (ψ n y)).toReal)
      atTop (𝓝 (riemannianEDistOf ((euclideanMetric (E := ℝ)).prod h) x y).toReal) := by
  obtain ⟨φ,_,heq,hb⟩ := exists_calibrated_charts_of_compact_level g f hc hsol hα h hdim
    i hi hinj himm c hlevel hreg d hd hzero hE hT hC hRm hlink
  let g' := (euclideanMetric (E := ℝ)).prod h
  dsimp only
  intro x y
  have h := tendsto_translated_ambient_distance g'
    (fun n => scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g) φ
    (isCompact_axial_product_ball h) hb x y
  simp only [heq] at h
  exact h

/-- Ambient product distances with the unit Hamilton normalization. -/
theorem translated_physical_distances_of_compact_level (h : SmoothRiemannianMetric J N)
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (hinj : ∀ n, Injective (i n))
    (himm : ∀ n z, Injective (mfderiv J I (i n) z)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (hreg : ∀ n z, gradFun g f (i n z) ≠ 0)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = 1)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ z,
      curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v) :
    let ψ := fun n (q : ℝ × N) => Φ (q.1 / d n) (i n q.2)
    ∀ x y : ℝ × N, Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g) (ψ n x) (ψ n y)).toReal)
      atTop (𝓝 (riemannianEDistOf ((euclideanMetric (E := ℝ)).prod h) x y).toReal) := by
  have hh := calibrated_physical_distances_of_compact_level g f hc hsol
    (α := 1) one_pos h hdim i hi hinj himm c hlevel hreg d hd hzero
    (by simpa only [one_pow] using hE) hT hC hRm hlink
  dsimp only
  intro x y
  have hmap : (fun n (q : ℝ × N) => Φ (q.1 / (1 * d n)) (i n q.2)) =
      (fun n (q : ℝ × N) => Φ (q.1 / d n) (i n q.2)) := by simp only [one_mul]
  let Q (ψ : ℕ → ℝ × N → M) := Tendsto (fun n => (riemannianEDistOf
    (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g) (ψ n x) (ψ n y)).toReal)
    atTop (𝓝 (riemannianEDistOf ((euclideanMetric (E := ℝ)).prod h) x y).toReal)
  change Q (fun n q => Φ (q.1 / d n) (i n q.2))
  rw [← hmap]
  exact hh x y

/-- The unmodified physical clock and dilations for arbitrary positive Hamilton energy. -/
theorem raw_physical_distances_of_compact_level {energy : ℝ} (hpos : 0 < energy)
    (h : SmoothRiemannianMetric J N)
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (hinj : ∀ n, Injective (i n))
    (himm : ∀ n z, Injective (mfderiv J I (i n) z)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (hreg : ∀ n z, gradFun g f (i n z) ≠ 0)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = energy)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ z,
      curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v) :
    let ψ := fun n (q : ℝ × N) => Φ (q.1 / (Real.sqrt energy * d n)) (i n q.2)
    ∀ x y : ℝ × N, Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g) (ψ n x) (ψ n y)).toReal)
      atTop (𝓝 (riemannianEDistOf ((euclideanMetric (E := ℝ)).prod h) x y).toReal) := by
  exact calibrated_physical_distances_of_compact_level g f hc hsol (Real.sqrt_pos.mpr hpos)
    h hdim i hi hinj himm c hlevel hreg d hd hzero
    (by simpa only [Real.sq_sqrt hpos.le] using hE) hT hC hRm hlink

end BryantBlueprint.SteadyTranslation
