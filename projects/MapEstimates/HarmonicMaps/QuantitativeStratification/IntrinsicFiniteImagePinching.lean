/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartBounds

/-!
# Actual intrinsic energy on the same canonical finite prefix

The map F already includes the physical
rescaling: its metric Lipschitz coefficient on B4 is beta times R0.

The carrier and finite image come from the same CutoffData, plane family and
seed. Only old-limit-carrier pinching/density certificates are inputs. The
fixed outer baseline stays at the old point and physical radius 8 R0; it is
not transferred successively through inner ancestors. The conclusion concerns
the actual original-map corrected energies at F y, at radii R0 q and 2 R0.

No symmetry, construction of a curved family, mass estimate, or endpoint is
asserted. Instantiation with the manifold U and its restricted metric does
not extend a map outside its original open source.

Source: Chow--Jiang--Naber, Chapter9, intrinsic_prefix_pinching, V181.
-/
noncomputable section
open Bundle Manifold Set Metric MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

section Intrinsic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Old-carrier certificates transfer to the actual fourfold finite image of
the same family. The physical metric displacement is derived from the common
seed and the supplied map's pairwise bound; no desired energy estimate is an
input. The source dimension in the constant is the manifold model dimension. -/
theorem correctedIntrinsicDirichletEnergy_pinching_on_fourfold_finiteImage
    {c : V → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : V → ℝ → AffineSubspace ℝ V}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (N : ℕ) (hN : 0 < N)
    (g : SmoothRiemannianMetric I M) {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (F : V → M) (K : ℝ) {R₀ β ζ M₀ : ℝ}
    (hR₀ : 0 < R₀) (hβ : 0 ≤ β)
    (hβκ : β * (((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999) ≤ 1)
    (hmap : ∀ z ∈ ball (0 : V) 4, ∀ w ∈ ball (0 : V) 4,
      riemannianEDistOf g (F z) (F w) ≤ ENNReal.ofReal (β * R₀ * dist z w))
    (hmono : ∀ z ∈ ball (0 : V) 4,
      MonotoneOn (correctedIntrinsicDirichletEnergy hu (F z) K) (Ioc 0 (8 * R₀)))
    (hbudget : ∀ z ∈ ball (0 : V) 4,
      correctedIntrinsicDirichletEnergy hu (F z) K (8 * R₀) ≤ M₀) :
    let S := range (fun b => (4 : ℝ) • D.limitMap hF b)
    let cp := fun z : V => 4 * c ((1 / 4 : ℝ) • z)
    LipschitzWith 2 cp →
    (∀ x ∈ S ∩ ball (0 : V) 4, cp x ≤ 1 / 2) →
    (∀ x ∈ S ∩ ball (0 : V) 4, 0 < cp x →
      correctedIntrinsicDirichletEnergy hu (F x) K (8 * R₀) -
        correctedIntrinsicDirichletEnergy hu (F x) K (R₀ * (cp x / 100)) ≤ ζ) →
    (∀ x ∈ S ∩ ball (0 : V) 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (correctedIntrinsicDirichletEnergy hu (F x) K)
          (𝓝[>] 0) (𝓝 l) ∧
        correctedIntrinsicDirichletEnergy hu (F x) K (8 * R₀) - l ≤ ζ) →
    ∀ y ∈ ((fun z : V => (4 : ℝ) • z) '' D.finiteImage hF (N + 1)) ∩ ball (0 : V) 3,
      let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
      let q : ℝ := max (cp y) (8 * (1 / 1000 : ℝ) ^ N)
      0 < q ∧ q ≤ 1 ∧
      0 ≤ correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
        correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ∧
      correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
        correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ≤
          ζ + (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * M₀ * (β * κ) := by
  classical
  dsimp only
  intro hLip hcut hpinch hzero y hy
  let S := range (fun b => (4 : ℝ) • D.limitMap hF b)
  let cp : V → ℝ := fun z => 4 * c ((1 / 4 : ℝ) • z)
  let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
  let f : ℝ := 8 * (1 / 1000 : ℝ) ^ N
  let q : ℝ := max (cp y) f
  have hf : 0 < f := by dsimp only [f]; positivity
  obtain ⟨b, _hb, htail₀⟩ :=
    D.exists_common_seed_limit_of_mem_fourfold_finiteImage_succ
      hF hsmall N (0 : V) (by simpa only [zero_add] using hy.1)
  let x : V := (4 : ℝ) • D.limitMap hF b
  have htail : dist y x ≤ κ * f := by
    simpa only [zero_add] using htail₀
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; positivity
  have hκ : κ ≤ 1 / 4 := by
    have hh : ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    dsimp only [κ]
    linarith
  have hfsmall : f ≤ 1 / 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by norm_num : (1 / 1000 : ℝ) ≤ 1) (n := j)
    dsimp only [f]
    rw [pow_succ]
    nlinarith only [hp]
  have htailSmall : dist y x ≤ 1 / 16 :=
    htail.trans ((mul_le_mul hκ hfsmall hf.le (by norm_num)).trans_eq (by norm_num))
  have hx4 : x ∈ ball (0 : V) 4 := by
    have hh := dist_triangle x y (0 : V)
    rw [dist_comm x y] at hh
    have hy3 : dist y (0 : V) < 3 := hy.2
    change dist x (0 : V) < 4
    linarith
  have hy4 : y ∈ ball (0 : V) 4 := ball_subset_ball (by norm_num) hy.2
  have hx : x ∈ S ∩ ball (0 : V) 4 := ⟨⟨b, rfl⟩, hx4⟩
  have hcx0 : 0 ≤ cp x := by
    have hxunit : (1 / 4 : ℝ) • x ∈ ball (0 : V) 1 := by
      rw [mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hn : ‖x‖ < 4 := by simpa only [mem_ball, dist_zero_right] using hx4
      linarith
    exact mul_nonneg (by norm_num) (hF.cutoff_bounds _ hxunit).1
  have hcx : cp x ≤ 1 / 2 := hcut x hx
  have hLipxy : |cp y - cp x| ≤ 2 * dist y x := by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using hLip.dist_le_mul y x
  have hcpy : cp y ≤ 5 / 8 := by
    have hh := le_abs_self (cp y - cp x)
    linarith
  have hq : 0 < q := hf.trans_le (le_max_right _ _)
  have hq1 : q ≤ 1 := max_le (by linarith) (by linarith)
  have hdist : dist y x ≤ κ * q :=
    htail.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hκ0)
  have hcxq : cp x ≤ 3 * q / 2 := by
    have hh := neg_le_abs (cp y - cp x)
    have hcyq : cp y ≤ q := le_max_left _ _
    have hκq := mul_le_mul_of_nonneg_right hκ hq.le
    linarith only [hh, hLipxy, hcyq, hdist, hκq]
  have hcutq : cp x / 100 < q := by linarith only [hcxq, hq]
  have hRq : 0 < R₀ * q := mul_pos hR₀ hq
  have hRqR : R₀ * q ≤ R₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 hR₀.le
  have hmonox := hmono x hx4
  have hpinchq : correctedIntrinsicDirichletEnergy hu (F x) K (8 * R₀) -
      correctedIntrinsicDirichletEnergy hu (F x) K (R₀ * q) ≤ ζ := by
    rcases eq_or_lt_of_le hcx0 with hcz | hcp
    · obtain ⟨l, hl, hgap⟩ := hzero x hx hcz.symm
      have hle : l ≤ correctedIntrinsicDirichletEnergy hu (F x) K (R₀ * q) := by
        apply le_of_tendsto hl
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hRq)] with s hs hsR
        exact hmonox ⟨hs, hsR.le.trans (by linarith)⟩
          ⟨hRq, by linarith⟩ hsR.le
      linarith
    · have hscale : R₀ * (cp x / 100) ≤ R₀ * q :=
        mul_le_mul_of_nonneg_left hcutq.le hR₀.le
      have hle := hmonox
        ⟨mul_pos hR₀ (div_pos hcp (by norm_num)), hscale.trans (by linarith)⟩
        ⟨hRq, by linarith⟩ hscale
      have hgap := hpinch x hx hcp
      linarith
  have hxy : riemannianEDistOf g (F x) (F y) ≤
      ENNReal.ofReal ((β * κ) * (R₀ * q)) := by
    apply (hmap x hx4 y hy4).trans
    apply ENNReal.ofReal_le_ofReal
    have hdistxy : dist x y ≤ κ * q := by
      calc
        dist x y = dist y x := dist_comm _ _
        _ ≤ κ * q := hdist
    calc
      β * R₀ * dist x y ≤ β * R₀ * (κ * q) :=
        mul_le_mul_of_nonneg_left hdistxy (mul_nonneg hβ hR₀.le)
      _ = (β * κ) * (R₀ * q) := by ring
  have hupper := correctedIntrinsicDirichletEnergy_drop_near_center_le
    hu (F x) (F y) K hRq hRqR (mul_nonneg hβ hκ0) hβκ hxy
      hmonox (hbudget x hx4) hpinchq
  have hlower := hmono y hy4
    ⟨hRq, by linarith⟩ ⟨by positivity, by linarith⟩
    (by linarith : R₀ * q ≤ 2 * R₀)
  exact ⟨hq, hq1, sub_nonneg.mpr hlower, hupper⟩

end Intrinsic

section OriginalOpenSource

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The original open-source geometry supplies the monotonicity, fixed budget
and restricted-distance bound for the same finite-image transfer. The supplied
map and its ambient metric bound precede the Sobolev map and all old-carrier
certificates. The only zero extension is the scalar density in the B2 budget. -/
theorem correctedIntrinsicDirichletEnergy_restrictOpen_pinching_on_fourfold_finiteImage
    {c : V → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : V → ℝ → AffineSubspace ℝ V}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (N : ℕ) (hN : 0 < N)
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (F : V → U) (hcenters : ∀ z ∈ ball (0 : V) 4,
      (F z : M) ∈ riemannianBallOf g p (3 / 2))
    {R₀ β ζ : ℝ} (hR₀ : 0 < R₀) (hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hmap : ∀ z ∈ ball (0 : V) 4, ∀ w ∈ ball (0 : V) 4,
      riemannianEDistOf g (F z).val (F w).val ≤ ENNReal.ofReal (β * R₀ * dist z w)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    8 * R₀ ≤ ρ →
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun z => u z a)},
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ z in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) z
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ
      let S := range (fun b => (4 : ℝ) • D.limitMap hF b)
      let cp := fun z : V => 4 * c ((1 / 4 : ℝ) • z)
      LipschitzWith 2 cp →
      (∀ x ∈ S ∩ ball (0 : V) 4, cp x ≤ 1 / 2) →
      (∀ x ∈ S ∩ ball (0 : V) 4, 0 < cp x →
        correctedIntrinsicDirichletEnergy hu (F x) K (8 * R₀) -
          correctedIntrinsicDirichletEnergy hu (F x) K (R₀ * (cp x / 100)) ≤ ζ) →
      (∀ x ∈ S ∩ ball (0 : V) 4, cp x = 0 →
        ∃ l : ℝ, Tendsto (correctedIntrinsicDirichletEnergy hu (F x) K)
            (𝓝[>] 0) (𝓝 l) ∧
          correctedIntrinsicDirichletEnergy hu (F x) K (8 * R₀) - l ≤ ζ) →
      ∀ y ∈ ((fun z : V => (4 : ℝ) • z) '' D.finiteImage hF (N + 1)) ∩ ball (0 : V) 3,
        let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
        let q : ℝ := max (cp y) (8 * (1 / 1000 : ℝ) ^ N)
        0 < q ∧ q ≤ 1 ∧
        0 ≤ correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
          correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ∧
        correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
          correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ≤
            ζ + (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * M₀ * (β * κ) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro hwindow n u hu hs Λ henergy
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let M₀ := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
    ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ
  have hgeo := NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hmapU : ∀ z ∈ ball (0 : V) 4, ∀ w ∈ ball (0 : V) 4,
      riemannianEDistOf (g.restrictOpen U) (F z) (F w) ≤
        ENNReal.ofReal (β * R₀ * dist z w) := by
    intro z hz w hw
    have hball : riemannianBallOf g (F z).val (4 * ρ) ⊆ U :=
      ((hgeo.2.2 (F z).val (hcenters z hz)).1).trans hU
    have hzw : dist z w < 8 := by
      have ht := dist_triangle z (0 : V) w
      rw [dist_comm (0 : V) w] at ht
      have hz4 : dist z (0 : V) < 4 := hz
      have hw4 : dist w (0 : V) < 4 := hw
      linarith
    have hbound : β * R₀ * dist z w < 4 * ρ := by
      have hh : β * R₀ * dist z w ≤ (2 * R₀) * 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hβ2 hR₀.le) hzw.le
          dist_nonneg (by positivity)
      linarith [hgeo.1]
    have hwball : (F w).val ∈ riemannianBallOf g (F z).val (4 * ρ) :=
      (hmap z hz w hw).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * ρ)).mpr hbound)
    rw [Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_mem_ball
      g U (F z) (F w) hball hwball]
    exact hmap z hz w hw
  have hmono : ∀ z ∈ ball (0 : V) 4,
      MonotoneOn (correctedIntrinsicDirichletEnergy hu (F z) K) (Ioc 0 (8 * R₀)) := by
    intro z hz
    exact (monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
      g p U hU hK hι hinj hsec hs (F z) (hcenters z hz)).mono
        (fun r hr => ⟨hr.1, hr.2.trans hwindow⟩)
  have hbudget : ∀ z ∈ ball (0 : V) 4,
      correctedIntrinsicDirichletEnergy hu (F z) K (8 * R₀) ≤ M₀ := by
    intro z hz
    exact correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
      g p U hU hK hι hinj hsec hs henergy (F z) (hcenters z hz)
        (8 * R₀) (by positivity) hwindow
  have hκ : ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999 ≤ 1 / 4 := by
    have hh : ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    linarith
  have hβκ : β * (((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999) ≤ 1 := by
    have hh := mul_le_mul hβ2 hκ (by positivity)
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  exact correctedIntrinsicDirichletEnergy_pinching_on_fourfold_finiteImage
    D hF hsmall N hN (g.restrictOpen U) hu F K hR₀ hβ hβκ hmapU hmono hbudget

end OriginalOpenSource

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set Metric MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same retained normal chart discharges the geometric hypotheses of the
canonical finite-prefix pinching transfer on the original open source. Neither
a metric Lipschitz estimate nor a new chart or weak witness is an input. -/
theorem correctedIntrinsicDirichletEnergy_pinching_on_fourfold_finiteImage_of_normal_chart
    {c : E → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (N : ℕ) (hN : 0 < N)
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : M) (hx : x ∈ riemannianBallOf g p 1) {R₀ ζ : ℝ} (hR₀ : 0 < R₀) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞),
      Ψ.source = ball (0 : E) (2 * ρ) →
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) →
      8 * R₀ ≤ ρ →
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      ∀ {n : ℕ} {u : U → Fin n → ℝ}
        {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun z => u z a)},
        IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
        (∫ z in riemannianBallOf g p 2,
          ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) z
            ∂riemannianVolumeMeasure I M g) ≤ Λ →
        let F : E → U := fun z => Ψ (R₀ • z)
        let M₀ := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
          ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ
        let S := range (fun b => (4 : ℝ) • D.limitMap hF b)
        let cp := fun z : E => 4 * c ((1 / 4 : ℝ) • z)
        LipschitzWith 2 cp →
        (∀ z ∈ S ∩ ball (0 : E) 4, cp z ≤ 1 / 2) →
        (∀ z ∈ S ∩ ball (0 : E) 4, 0 < cp z →
          correctedIntrinsicDirichletEnergy hu (F z) K (8 * R₀) -
            correctedIntrinsicDirichletEnergy hu (F z) K (R₀ * (cp z / 100)) ≤ ζ) →
        (∀ z ∈ S ∩ ball (0 : E) 4, cp z = 0 →
          ∃ l : ℝ, Tendsto (correctedIntrinsicDirichletEnergy hu (F z) K)
              (𝓝[>] 0) (𝓝 l) ∧
            correctedIntrinsicDirichletEnergy hu (F z) K (8 * R₀) - l ≤ ζ) →
        ∀ y ∈ ((fun z : E => (4 : ℝ) • z) '' D.finiteImage hF (N + 1)) ∩ ball (0 : E) 3,
          let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
          let q : ℝ := max (cp y) (8 * (1 / 1000 : ℝ) ^ N)
          0 < q ∧ q ≤ 1 ∧
          0 ≤ correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
            correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ∧
          correctedIntrinsicDirichletEnergy hu (F y) K (2 * R₀) -
            correctedIntrinsicDirichletEnergy hu (F y) K (R₀ * q) ≤
              ζ + (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * M₀ *
                ((161 / 160 : ℝ) * κ) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
    Ψ.source = ball (0 : E) (2 * ρ) → _
  intro Ψ hsrc hval hwindow
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let F : E → U := fun z => Ψ (R₀ • z)
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hcurve : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hh := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hcontain : riemannianBallOf g x (2 * ρ) ⊆ riemannianBallOf g p 2 := by
    intro q hq
    calc riemannianEDistOf g p q
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g p x q
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (2 * ρ) :=
        ENNReal.add_lt_add hx hq
      _ = ENNReal.ofReal (1 + 2 * ρ) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hsecx : ∀ q ∈ riemannianBallOf g x (2 * ρ), ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 :=
    fun q hq => hsec q (hcontain hq)
  have hnorm (z : E) (hz : z ∈ ball (0 : E) 4) : ‖R₀ • z‖ < 4 * R₀ := by
    have hh : ‖z‖ < 4 := by simpa only [mem_ball, dist_zero_right] using hz
    rw [norm_smul, Real.norm_of_nonneg hR₀.le]
    nlinarith
  have hscaled (z : E) (hz : z ∈ ball (0 : E) 4) : R₀ • z ∈ Ψ.source := by
    rw [hsrc, mem_ball, dist_zero_right]
    have hh := hnorm z hz
    linarith
  have hinjx : InjOn (framedExpMap g x) (ball (0 : E) (2 * ρ)) := by
    intro z hz w hw heq
    have hz' : z ∈ Ψ.source := hsrc.symm ▸ hz
    have hw' : w ∈ Ψ.source := hsrc.symm ▸ hw
    apply Ψ.injOn hz' hw'
    apply Subtype.ext
    exact (hval z hz').trans (heq.trans (hval w hw').symm)
  have hcenters : ∀ z ∈ ball (0 : E) 4,
      (F z : M) ∈ riemannianBallOf g p (3 / 2) := by
    intro z hz
    have hdom := exp_dom_of_inj g x hinjx (hsrc ▸ hscaled z hz)
    have hd := riemannianEDistOf_expMap_le g x hdom
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g x (framedExpMap g x (R₀ • z)) ≤
      ENNReal.ofReal ‖R₀ • z‖ at hd
    have hrad : riemannianEDistOf g x (F z : M) < ENNReal.ofReal (4 * R₀) := by
      dsimp only [F]
      rw [hval (R₀ • z) (hscaled z hz)]
      exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hnorm z hz))
    calc riemannianEDistOf g p (F z : M)
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x (F z : M) :=
          riemannianEDistOf_triangle g p x (F z : M)
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (4 * R₀) :=
        ENNReal.add_lt_add hx hrad
      _ = ENNReal.ofReal (1 + 4 * R₀) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hmap : ∀ z ∈ ball (0 : E) 4, ∀ w ∈ ball (0 : E) 4,
      riemannianEDistOf g (F z).val (F w).val ≤
        ENNReal.ofReal ((161 / 160 : ℝ) * R₀ * dist z w) := by
    intro z hz w hw
    have hh := NormalCoordinates.riemannianEDistOf_le_of_open_normal_chart
      g x U Ψ hsrc hval hcurve hsecx (hscaled z hz) (hscaled w hw)
    have hdist : dist (R₀ • z) (R₀ • w) = R₀ * dist z w := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR₀.le,
        ← dist_eq_norm]
    rw [hdist, ← mul_assoc] at hh
    exact (riemannianEDistOf_le_restrictOpen g U (F z) (F w)).trans hh
  dsimp only
  intro n u hu hs Λ henergy
  exact correctedIntrinsicDirichletEnergy_restrictOpen_pinching_on_fourfold_finiteImage
    D hF hsmall N hN g p U hU hK hι hinj hsec F hcenters hR₀
      (by norm_num : (0 : ℝ) ≤ 161 / 160) (by norm_num : (161 / 160 : ℝ) ≤ 2)
      hmap hwindow hs henergy

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
