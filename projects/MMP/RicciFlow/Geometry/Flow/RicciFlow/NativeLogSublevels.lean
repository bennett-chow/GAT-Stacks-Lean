/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Sard
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalHermitian

/-! # Regular Levi sublevels of the logarithm on the open union -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Values of L outside W play no role. -/
def nativeProperLog (W : TopologicalSpace.Opens M) (L : M → ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ L (W : Set M) ∧
    (∀ x ∈ (W : Set M), 1 ≤ L x) ∧
    ∀ z : ℝ, IsCompact {x : M | x ∈ (W : Set M) ∧ L x ≤ z}

/-- The selected domains and germ identities precede all times and metrics. -/
def nativeRegularLogContract (W : TopologicalSpace.Opens M) (L : M → ℝ) : Prop :=
  nativeProperLog (E := E) W L →
    ∃ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ),
      let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
      let Ω := fun j => domain (ρ j) (l j)
      (⋃ j, O j) = (W : Set M) ∧
      (∀ j, IsCompact (Ω j) ∧ RegularLevel (E := E) (ρ j) (l j) ∧ Ω j ⊆ O (j + 1)) ∧
      (∀ j, ∀ x ∈ Ω j, x ∈ (W : Set M) ∧
        (ρ j : M → ℝ) =ᶠ[𝓝 x] (fun y => -((j : ℝ) + 3) + L y)) ∧
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
        (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian g L x Y Y) →
        ∀ j, LeviNonnegative g (ρ j) (l j)

/-- Input from the proper slab. No regular level, sequence of domains,
boundary sign or compact auxiliary function is part of these data. -/
def nativeLogGeometry {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (s c : ℝ) : Prop :=
  let g := S.family.metric
  let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
  let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
    tensorSq (g t) (ricciBilinear (g t)) x
  let ν := volume.restrict (Ioo 0 (c - s))
  (∀ t ∈ Ioo s c, IsKahler (g t)) ∧
    Integrable (fun r => ∫ x, C (s + r) x ∂m (s + r)) ν ∧
    ∃ (W : TopologicalSpace.Opens M) (L : M → ℝ) (B V : ℝ),
      nativeProperLog (E := E) W L ∧ 0 ≤ B ∧
      (∀ t ∈ Icc s c, IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V ∧
        ∀ x ∈ (W : Set M), laplacian (LeviCivita (g t)) (g t) L x ≤ B) ∧
      (∀ᵐ r ∂ν, Integrable (C (s + r)) (m (s + r)) ∧
        (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian (g (s + r)) L x Y Y) ∧
        (∀ᵐ x ∂m (s + r), x ∈ (W : Set M)))

/-- Produce the full geometric input of the actual killed heat construction. -/
def nativeLogSublevelsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ s c : ℝ, nativeLogGeometry S s c → nativeSublevelGeometry S s c

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma one_sublevel (W : TopologicalSpace.Opens M) (L : M → ℝ)
    (h : nativeProperLog (E := E) W L) (j : ℕ) :
    ∃ (ρ : Sc) (l : ℝ), IsCompact (domain ρ l) ∧ RegularLevel (E := E) ρ l ∧
      (∀ x ∈ (W : Set M), L x ≤ (j : ℝ) + 1 → ρ x < l) ∧
      ∀ x ∈ domain ρ l, x ∈ (W : Set M) ∧ L x ≤ (j : ℝ) + 2 ∧
        (ρ : M → ℝ) =ᶠ[𝓝 x] (fun y => -((j : ℝ) + 3) + L y) := by
  let K := {x : M | x ∈ (W : Set M) ∧ L x ≤ (j : ℝ) + 2}
  have hk : IsCompact K := h.2.2 _
  obtain ⟨χ, hχ, hs, ht, hp, ho⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := II) hk W.isOpen (fun _ hx => hx.1)
  let f := fun x => χ x * (-((j : ℝ) + 3) + L x)
  have hf : ContMDiff II 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ (W : Set M)
    · exact (hχ x).mul (contMDiffAt_const.add (h.1.contMDiffAt (W.isOpen.mem_nhds hx)))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)] with y hy
    change χ y * _ = 0
    rw [hy, Pi.zero_apply, zero_mul]
  let ρ : Sc := ⟨f, hf⟩
  have hρ : HasCompactSupport ρ := hs.mul_right
  obtain ⟨l, hl, hr⟩ := hf.exists_regular_value_of_hasCompactSupport hρ
    (show (-2 : ℝ) < -1 by norm_num)
  have heg (x) (hx : x ∈ K) : f =ᶠ[𝓝 x] fun y => -((j : ℝ) + 3) + L y := by
    filter_upwards [(eventually_nhdsSet_iff_forall.mp ho) x hx] with y hy
    unfold f
    rw [hy, Pi.one_apply, one_mul]
  have hi : domain ρ l ⊆ K := by
    intro x hx
    change χ x * (-((j : ℝ) + 3) + L x) ≤ l at hx
    have hw : x ∈ (W : Set M) := by
      apply ht
      apply subset_tsupport
      change χ x ≠ 0
      intro hz
      rw [hz, zero_mul] at hx
      linarith [hl.2]
    refine ⟨hw, ?_⟩
    by_contra! hlt
    have he := mul_le_mul_of_nonneg_left
      (show -1 ≤ -((j : ℝ) + 3) + L x by linarith) (hp x).1
    linarith [hl.2, (hp x).2]
  refine ⟨ρ, l, hk.of_isClosed_subset (isClosed_le hf.continuous continuous_const) hi,
    hr, ?_, ?_⟩
  · intro x hx hL
    change f x < l
    rw [(heg x ⟨hx, by linarith⟩).self_of_nhds]
    linarith [hl.1]
  intro x hx
  exact ⟨(hi hx).1, (hi hx).2, heg x (hi hx)⟩

omit [SigmaCompactSpace M] in
/-- A single exhaustion works simultaneously for all compatible metrics. -/
theorem native_regular_log (W : TopologicalSpace.Opens M) (L : M → ℝ) :
    nativeRegularLogContract (E := E) W L := by
  intro h
  choose ρ l hk hr hlo hhi using one_sublevel W L h
  refine ⟨ρ, l, ?_, fun j => ⟨hk j, hr j, ?_⟩,
    fun j x hx => ⟨(hhi j x hx).1, (hhi j x hx).2.2⟩, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact (hhi j x (le_of_lt (show ρ j x < l j from hj))).1
    intro hx
    obtain ⟨j, hj⟩ := exists_nat_gt (L x)
    exact mem_iUnion.mpr ⟨j, hlo j x hx (by linarith)⟩
  · intro x hx
    apply hlo (j + 1) x (hhi j x hx).1
    push_cast
    linarith [(hhi j x hx).2.1]
  intro g hg j x hx Y _ _
  obtain ⟨hxW, _, he⟩ := hhi j x (le_of_eq hx)
  have hess := (hessFun_congr g he).trans
    (DifferentialGeometry.Geometry.Connection.hessFun_add_const g _ W.isOpen h.1 hxW)
  unfold hermitianHessian
  rw [hess]
  exact hg x hxW Y

private lemma log_cost {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (s c : ℝ) (W : TopologicalSpace.Opens M)
    (L : M → ℝ) (B V : ℝ) (hp : nativeProperLog (E := E) W L) (hb : 0 ≤ B)
    (hv : ∀ t ∈ Icc s c, let g := S.family.metric t
      let m := riemannianVolumeMeasure II M g
      IsFiniteMeasure m ∧ m.real univ ≤ V ∧
        ∀ x ∈ (W : Set M), laplacian (LeviCivita g) g L x ≤ B) :
    nativeOpenLogSlab S W c (c - s) := by
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  let f : C^∞⟮II, W; ℝ⟯ := ⟨fun x => L x, fun x =>
    (contMDiffAt_subtype_iff (U := W) (x := x)).mpr
      (hp.1.contMDiffAt (W.isOpen.mem_nhds x.property))⟩
  unfold nativeOpenLogSlab
  rw [sub_sub_cancel]
  refine ⟨f, B * V, fun x => hp.2.1 _ x.property, ?_, ?_⟩
  · intro z
    have hi := Topology.IsInducing.subtypeVal.isCompact_preimage' (hp.2.2 z)
      (show _ ⊆ range (Subtype.val : W → M) by rw [Subtype.range_coe]; exact fun _ h => h.1)
    convert hi using 1
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  intro r hr
  let g := S.family.metric (s + r)
  let m := riemannianVolumeMeasure II M g
  let ν := riemannianVolumeMeasure II W (g.restrictOpen W)
  obtain ⟨hf, hV, hL⟩ := hv (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hvol : ν univ ≤ m univ := by
    have e : (Measure.map (Subtype.val : W → M) ν) univ = ν univ :=
      Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ
    rw [← e, map_riemannianVolumeMeasure_restrictOpen g W, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ _)
  have : IsFiniteMeasure m := hf
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hvol (measure_lt_top m _)⟩
  refine ⟨fun _ => B, integrable_const (μ := ν) _, ?_, fun x => ⟨hb, ?_⟩⟩
  · change (∫ _ : W, B ∂ν) ≤ B * V
    rw [integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono (measure_ne_top m _) hvol).trans hV) hb
  have hd : ΔG (g.restrictOpen W) (-f) x = -ΔG (g.restrictOpen W) f x :=
    Δ_g_neg _ f.contMDiff
  have hl : laplacian (LeviCivita (g.restrictOpen W)) (g.restrictOpen W) f x =
      ΔG (g.restrictOpen W) f x := laplacian_levi_eq _ f.contMDiff x
  change -B ≤ ΔG (g.restrictOpen W) (-f) x
  rw [hd, neg_le_neg_iff, ← hl]
  exact (laplacian_restrictOpen_of_contMDiffAt g W
    ((hp.1.contMDiffAt (W.isOpen.mem_nhds x.property)).of_le (by simp))).trans_le
    (hL x x.property)

/-- Produce the geometric data for the Hermitian action estimate from
the single open logarithm, using its actual upper Laplacian bound. -/
theorem native_log_sublevels {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLogSublevelsContract S := by
  intro s c hG
  obtain ⟨hk, hi, W, L, B, V, hp, hb, hv, ha⟩ := hG
  obtain ⟨ρ, l, hu, hρ, _, hlev⟩ := native_regular_log (E := E) W L hp
  refine ⟨hk, hi, ρ, l, W, hu, log_cost S s c W L B V hp hb hv, hρ, ?_⟩
  filter_upwards [ha] with t ht
  exact ⟨ht.1, hlev _ ht.2.1, ht.2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
