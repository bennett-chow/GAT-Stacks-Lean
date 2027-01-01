/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicCutoffCover
import HarmonicMaps.Topology.Algebra.Support
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Calculus.NestedCutoffFamily
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# A physical nested cutoff family in every retained normal chart

One sequence of finite center sets is selected before all charts, queries
and terminal stages. Original-distance support margins give a quantitative
parent plateau halo. The literal normalized radial weights feed the existing
finite nested partition and its first-derivative aggregate. This does not
supply assigned-plane coherence, graph recurrences, or recursive mass bounds.
-/

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

open NormalCoordinates Exponential

section Nesting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every child closed-support point has a closed physical halo of twice
the parent radius on which the parent sum is locally one. The strict margin
is obtained in the original extended distance, including disconnected sources. -/
theorem intrinsic_cutoff_halo_of_cover
    (g : SmoothRiemannianMetric I M) (A : ℕ → Set M) (J : ℕ → Finset M)
    (φ : ℕ → M → M → ℝ) (r : ℕ → ℝ)
    (hmono : ∀ β, A (β + 1) ⊆ A β)
    (hr : ∀ β, 0 < r β) (hshrink : ∀ β, r (β + 1) ≤ r β / 1000)
    (hcenter : ∀ β, ∀ i ∈ J β, i ∈ A β)
    (hcover : ∀ β, ∀ x ∈ A β, ∃ i ∈ J β,
      riemannianEDistOf g x i ≤ ENNReal.ofReal (r β / 5))
    (hsupport : ∀ β, ∀ i ∈ J β,
      tsupport (φ β i) ⊆ riemannianClosedBallOf g i (4 * r β))
    (hplateau : ∀ β y, (∃ i ∈ J β, y ∈ riemannianBallOf g i (3 * r β)) →
      (fun x => ∑ i ∈ J β, φ β i x) =ᶠ[𝓝 y] (fun _ => 1)) :
    ∀ β z, z ∈ tsupport (fun x => ∑ i ∈ J (β + 1), φ (β + 1) i x) →
      ∀ y ∈ riemannianClosedBallOf g z (2 * r β),
        (fun x => ∑ i ∈ J β, φ β i x) =ᶠ[𝓝 y] (fun _ => 1) := by
  intro β z hz y hy
  have hu := Finset.tsupport_sum_subset (J (β + 1)) (φ (β + 1)) hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hu
  obtain ⟨hj, hzj⟩ := mem_iUnion.mp hj
  have hchild := hsupport (β + 1) j hj hzj
  obtain ⟨i, hi, hji⟩ := hcover β j (hmono β (hcenter (β + 1) j hj))
  apply hplateau β y ⟨i, hi, ?_⟩
  change riemannianEDistOf g i y < ENNReal.ofReal (3 * r β)
  change riemannianEDistOf g j z ≤ ENNReal.ofReal (4 * r (β + 1)) at hchild
  change riemannianEDistOf g z y ≤ ENNReal.ofReal (2 * r β) at hy
  have hij : riemannianEDistOf g i j ≤ ENNReal.ofReal (r β / 5) := by
    rw [riemannianEDistOf_comm]
    exact hji
  have hrparent := hr β
  have hrchild := hr (β + 1)
  have hiz : riemannianEDistOf g i z ≤
      ENNReal.ofReal (r β / 5 + 4 * r (β + 1)) := by
    calc
      _ ≤ riemannianEDistOf g i j + riemannianEDistOf g j z :=
        riemannianEDistOf_triangle g i j z
      _ ≤ ENNReal.ofReal (r β / 5) + ENNReal.ofReal (4 * r (β + 1)) :=
        add_le_add hij hchild
      _ = ENNReal.ofReal (r β / 5 + 4 * r (β + 1)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc
    _ ≤ riemannianEDistOf g i z + riemannianEDistOf g z y :=
      riemannianEDistOf_triangle g i z y
    _ ≤ ENNReal.ofReal (r β / 5 + 4 * r (β + 1)) + ENNReal.ofReal (2 * r β) :=
      add_le_add hiz hy
    _ = ENNReal.ofReal (r β / 5 + 4 * r (β + 1) + 2 * r β) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < ENNReal.ofReal (3 * r β) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r β)).mpr
        (by linarith [hshrink β])

/-- Neighborhood nesting follows from the quantitative parent plateau halo. -/
theorem intrinsic_cutoff_neighborhood_nesting_of_cover
    (g : SmoothRiemannianMetric I M) (A : ℕ → Set M) (J : ℕ → Finset M)
    (φ : ℕ → M → M → ℝ) (r : ℕ → ℝ)
    (hmono : ∀ β, A (β + 1) ⊆ A β)
    (hr : ∀ β, 0 < r β) (hshrink : ∀ β, r (β + 1) ≤ r β / 1000)
    (hcenter : ∀ β, ∀ i ∈ J β, i ∈ A β)
    (hcover : ∀ β, ∀ x ∈ A β, ∃ i ∈ J β,
      riemannianEDistOf g x i ≤ ENNReal.ofReal (r β / 5))
    (hsupport : ∀ β, ∀ i ∈ J β,
      tsupport (φ β i) ⊆ riemannianClosedBallOf g i (4 * r β))
    (hplateau : ∀ β y, (∃ i ∈ J β, y ∈ riemannianBallOf g i (3 * r β)) →
      (fun x => ∑ i ∈ J β, φ β i x) =ᶠ[𝓝 y] (fun _ => 1)) :
    ∀ β y, y ∈ tsupport (fun x => ∑ i ∈ J (β + 1), φ (β + 1) i x) →
      (fun x => ∑ i ∈ J β, φ β i x) =ᶠ[𝓝 y] (fun _ => 1) := by
  intro β z hz
  exact intrinsic_cutoff_halo_of_cover g A J φ r hmono hr hshrink hcenter hcover
    hsupport hplateau β z hz z (by
      change riemannianEDistOf g z z ≤ ENNReal.ofReal (2 * r β)
      rw [riemannianEDistOf_self]
      exact zero_le)

end Nesting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

open Classical in
/-- Nested subsets of the original unit ball have one sequence of literal
physical normalized radial cutoff families. The same finite nested partition
has its first-derivative budget in every supplied full normal chart, at every
genuine chart source point, without any uniform second-derivative hypothesis. -/
theorem exists_intrinsicRadialCutoff_nested_family :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ},
        0 ≤ K → 0 < ι →
        (∀ y ∈ riemannianBallOf g p (3 / 2),
          ENNReal.ofReal ι ≤ framedInjRadius g y) →
        (∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) →
        let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
        ∀ A : ℕ → Set M, (∀ β, A β ⊆ riemannianBallOf g p 1) →
        (∀ β, A (β + 1) ⊆ A β) →
        ∀ r₀ q : ℝ, 0 < r₀ → r₀ ≤ ρ / 4 → 0 < q → q ≤ 1 / 1000 →
        let r := fun β : ℕ => r₀ * q ^ β
        ∃ J : ℕ → Finset M,
          let raw := fun β i => intrinsicRadialCutoff g i ρ (r β)
          let φ := fun β => smoothNormalize (J β) (raw β) (1 / 1000) (1 / 100)
          let S := fun β x => ∑ i ∈ J β, φ β i x
          let Cₘ := 200 * (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C
          (∀ β,
            (∀ i ∈ J β, i ∈ A β) ∧
            (∀ i ∈ J β, ∀ j ∈ J β, i ≠ j →
              ENNReal.ofReal (r β / 5) < riemannianEDistOf g i j) ∧
            (∀ x ∈ A β, ∃ i ∈ J β,
              riemannianEDistOf g x i ≤ ENNReal.ofReal (r β / 5)) ∧
            (∀ i ∈ J β, ContMDiff I 𝓘(ℝ) ∞ (φ β i) ∧
              HasCompactSupport (φ β i) ∧ tsupport (φ β i) = tsupport (raw β i) ∧
              tsupport (φ β i) ⊆ riemannianClosedBallOf g i (4 * r β)) ∧
            (∀ i ∈ J β, ∀ x, 0 ≤ φ β i x) ∧
            ContMDiff I 𝓘(ℝ) ∞ (S β) ∧ HasCompactSupport (S β) ∧
            (∀ x, S β x ∈ Icc (0 : ℝ) 1) ∧
            (tsupport (S β) ⊆ ⋃ i ∈ J β, riemannianClosedBallOf g i (4 * r β)) ∧
            (∀ x, (∃ i ∈ J β, x ∈ riemannianBallOf g i (3 * r β)) →
              S β =ᶠ[𝓝 x] (fun _ => 1)) ∧
            (∀ x ∈ A β, S β =ᶠ[𝓝 x] (fun _ => 1)) ∧
            (∀ x : M, (((J β).filter (fun i => x ∈ tsupport (raw β i))).card : ℝ) ≤
              (42 : ℝ) ^ Module.finrank ℝ E)) ∧
          (∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 x] (fun _ => 1)) ∧
          (∀ β x, x ∈ tsupport (S (β + 1)) →
            ∀ y ∈ riemannianClosedBallOf g x (2 * r β), S β =ᶠ[𝓝 y] (fun _ => 1)) ∧
          (∀ n,
            (∀ i, ContMDiff I 𝓘(ℝ) ∞ (nestedCutoffPartition J φ S n i)) ∧
            (∀ i x, 0 ≤ nestedCutoffPartition J φ S n i x) ∧
            (∀ x, ∑ i, nestedCutoffPartition J φ S n i x = 1) ∧
            (∀ β, ∀ i ∈ J β,
              HasCompactSupport (nestedCutoffPiece φ S n β i) ∧
              tsupport (nestedCutoffPiece φ S n β i) ⊆
                riemannianClosedBallOf g i (4 * r β))) ∧
          ∀ b ∈ riemannianBallOf g p (3 / 2),
          ∀ F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
            F.source = Metric.ball (0 : E) (2 * ρ) → F.toFun = framedExpMap g b →
            ∀ z ∈ F.source,
              (∀ β,
                r β * (∑ i ∈ J β, ‖fderiv ℝ (fun w => raw β i (F w)) z‖) ≤
                    (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C ∧
                r β * (∑ i ∈ J β, ‖fderiv ℝ (fun w => φ β i (F w)) z‖) ≤ Cₘ) ∧
              ∀ (n : ℕ) (κ : ℝ), 0 < κ →
                let R := nestedCutoffScale (fun β => κ / q * r β) S n (F z)
                R * (∑ i,
                  ‖fderiv ℝ (fun w => nestedCutoffPartition J φ S n i (F w)) z‖) ≤
                    2 * (κ / q) * (1 + q⁻¹) * Cₘ := by
  classical
  obtain ⟨C, hC, hcover⟩ :=
    exists_intrinsicRadialCutoff_finite_cover (I := I) (M := M)
  refine ⟨C, hC, ?_⟩
  intro g p K ι hK hι hinj hsec
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro A hA hmono r₀ q hr₀ hr₀ρ hq hqsmall
  let r : ℕ → ℝ := fun β => r₀ * q ^ β
  have hr (β : ℕ) : 0 < r β := mul_pos hr₀ (pow_pos hq β)
  have hq₁ : q ≤ 1 := by linarith
  have hrle (β : ℕ) : r β ≤ ρ / 4 := by
    apply le_trans ?_ hr₀ρ
    simpa only [r, mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ (n := β) hq.le hq₁) hr₀.le
  have hstep (β : ℕ) : r (β + 1) = q * r β := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hshrink (β : ℕ) : r (β + 1) ≤ r β / 1000 := by
    rw [hstep]
    nlinarith [mul_le_mul_of_nonneg_right hqsmall (hr β).le]
  have hall (β : ℕ) := hcover g p hK hι hinj hsec (A β) (hA β) (r β) (hr β) (hrle β)
  choose J hJA hsep hnet hsmooth hnonneg hsub hfull hcoverage hover hbudget using hall
  let raw : ℕ → M → M → ℝ := fun β i => intrinsicRadialCutoff g i ρ (r β)
  let φ : ℕ → M → M → ℝ :=
    fun β => smoothNormalize (J β) (raw β) (1 / 1000) (1 / 100)
  let S : ℕ → M → ℝ := fun β x => ∑ i ∈ J β, φ β i x
  let Cₘ : ℝ := 200 * (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C
  have hSm (β : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (S β) :=
    ContMDiff.sum fun i hi => (hsmooth β i hi).1
  have hSv (β : ℕ) (x : M) : S β x ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.sum_nonneg (fun i hi => hnonneg β i hi x), hsub β x⟩
  have hSu (β : ℕ) : tsupport (S β) ⊆ ⋃ i ∈ J β, tsupport (φ β i) :=
    Finset.tsupport_sum_subset (J β) (φ β)
  have hball (β : ℕ) :
      tsupport (S β) ⊆ ⋃ i ∈ J β, riemannianClosedBallOf g i (4 * r β) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hSu β hx)
    obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, (hsmooth β i hi).2.2.2 hxi⟩⟩
  have hSc (β : ℕ) : HasCompactSupport (S β) :=
    (Finset.isCompact_biUnion (J β) (fun i hi => (hsmooth β i hi).2.1)).of_isClosed_subset
      (isClosed_tsupport _) (hSu β)
  have hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 x] (fun _ => 1) :=
    intrinsic_cutoff_neighborhood_nesting_of_cover g A J φ r hmono hr hshrink hJA hnet
      (fun β i hi => (hsmooth β i hi).2.2.2) hfull
  have hhalo : ∀ β x, x ∈ tsupport (S (β + 1)) →
      ∀ y ∈ riemannianClosedBallOf g x (2 * r β), S β =ᶠ[𝓝 y] (fun _ => 1) :=
    intrinsic_cutoff_halo_of_cover g A J φ r hmono hr hshrink hJA hnet
      (fun β i hi => (hsmooth β i hi).2.2.2) hfull
  have hsum (β : ℕ) (x : M) : (∑ i ∈ J β, φ β i x) = S β x := rfl
  have hpositive (β : ℕ) (x : M) (hx : 0 < S (β + 1) x) : S β x = 1 :=
    (hnest β x (subset_tsupport _ hx.ne')).eq_of_nhds
  refine ⟨J, ?_, hnest, hhalo, ?_, ?_⟩
  · intro β
    exact ⟨hJA β, hsep β, hnet β, hsmooth β, hnonneg β, hSm β, hSc β,
      hSv β, hball β, hfull β, hcoverage β, hover β⟩
  · intro n
    refine ⟨?_, nestedCutoffPartition_nonneg hnonneg (fun β x => (hSv β x).2) n,
      sum_nestedCutoffPartition_eq_one hsum hSv hpositive n, ?_⟩
    · intro i
      cases i with
      | none => exact contMDiff_const.sub (hSm 0)
      | some i =>
        change ContMDiff I 𝓘(ℝ) ∞ (nestedCutoffPiece φ S n i.1 i.2)
        unfold nestedCutoffPiece
        split_ifs
        · exact (contMDiff_const.sub (hSm _)).mul (hsmooth i.1 i.2 i.2.property).1
        · exact (hsmooth i.1 i.2 i.2.property).1
    · intro β i hi
      have hp := tsupport_nestedCutoffPiece_subset_original φ S n β i
      exact ⟨(hsmooth β i hi).2.1.of_isClosed_subset (isClosed_tsupport _) hp,
        hp.trans (hsmooth β i hi).2.2.2⟩
  · intro b hb F hsrc hF z hz
    have hlevel (β : ℕ) := hbudget β b hb F hsrc hF z hz
    refine ⟨hlevel, ?_⟩
    intro n κ hκ
    have hFmd : ContMDiffAt 𝓘(ℝ, E) I ∞ F z :=
      F.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hz)
    have hφdiff (β : ℕ) (i : M) (hi : i ∈ J β) :
        DifferentiableAt ℝ (fun w => φ β i (F w)) z :=
      (((hsmooth β i hi).1.contMDiffAt.comp z hFmd).contDiffAt).differentiableAt
        (by norm_num)
    have hCₘ : 0 ≤ Cₘ := by dsimp only [Cₘ]; positivity
    let M₀ : ℝ≥0 := ⟨Cₘ, hCₘ⟩
    have hb₁ (β : ℕ) :
        r β * (∑ i ∈ J β, ‖fderiv ℝ (fun w => φ β i (F w)) z‖) ≤ (M₀ : ℝ) :=
      (hlevel β).2
    exact sum_norm_fderiv_nestedCutoffPartition_comp_at_scale_le hnonneg hsum hSv
      (fun β => (hSm β).continuous) hnest F hFmd.continuousAt hφdiff hr hq hq₁ hκ
      hstep hb₁ n

end DifferentialGeometry.Geometry.Riemannian

end
