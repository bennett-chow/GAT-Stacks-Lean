/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDistance
import OriginalTerminalCoreSources

/-! # Physical distance tests using only regular starting evaluations -/
noncomputable section
open DifferentialGeometry Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology BoundedContinuousFunction ENNReal Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "II" => 𝓘(ℝ, E)

/-- Use positive unital terminal evaluations on the regular locus.
The test set uses all bounded continuous physical unit-Lipschitz sources. -/
def nativePhysicalDistanceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) : Prop :=
  Dense G → ∀ (a T B : ℝ) (W : TopologicalSpace.Opens M)
      (F : ℝ → (M →ᵇ ℝ) → X → ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let e := fun s => riemannianEDistOf (S.family.metric s)
    let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
    let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ F s f = g}
    a < T → 0 ≤ B → (∀ z, j z ∈ (W : Set M)) →
    (∀ s ∈ Ioo a T, ∀ u v, e s u v ≤ ENNReal.ofReal B) →
    (∀ z : G, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (j z),
      ∀ᶠ s in 𝓝[<] T, ∀ u ∈ V, e s (j z) u ≤ ENNReal.ofReal ε) →
    (∀ s ∈ Ioo a T, ∀ z : G, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ,
      L 1 = 1 ∧ (∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧ ∀ f, L f = F s f z) →
    (∀ z : G, ∀ b : M →ᵇ ℝ, HasCompactSupport b → tsupport (b : M → ℝ) ⊆ (W : Set M) →
      ContMDiff II 𝓘(ℝ) ∞ b → (∀ x, b x ∈ Icc (0 : ℝ) 1) → b (j z) = 1 →
      Tendsto (fun s => F s b z) (𝓝[<] T) (𝓝 1)) →
    (∀ s ∈ Ioo a T, ∀ f, unit s f → LipschitzWith 1 (F s f) ∧
      (∀ x : G, Tendsto (fun t => P s t f (j x)) (𝓝[<] T) (𝓝 (F s f x))) ∧
      ∀ t ∈ Ioo s T, ∀ u v, edist (P s t f u) (P s t f v) ≤ e t u v) →
    ∃ J : X → C(X, ℝ), LipschitzWith 1 J ∧
      (∀ x y, J x y = dist (J x) (J y)) ∧
      (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (J x) (J y)))) ∧
      (∀ s ∈ Ioo a T, ∀ f, unit s f → ∀ x y,
        dist (F s f x) (F s f y) ≤ dist (J x) (J y)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
        (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |F t f y - dist (J x) (J y)| ≤ ε) ∧
      TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
        (fun p => dist (J p.1) (J p.2)) (𝓝[<] T)

private lemma distance_source (g : SmoothRiemannianMetric II M) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ u v, riemannianEDistOf g u v ≤ ENNReal.ofReal B) (p : M) :
    ∃ f : M →ᵇ ℝ, (∀ u v, edist (f u) (f v) ≤ riemannianEDistOf g u v) ∧
      ∀ u, f u = (riemannianEDistOf g p u).toReal := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have he (u : M) : dist p u = (riemannianEDistOf g p u).toReal := dist_edist p u
  have hb (u : M) : ‖dist p u‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd p u)).trans
      (ENNReal.toReal_ofReal hB).le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (dist p) (continuous_const.dist
    continuous_id) B hb, ?_, he⟩
  intro u v
  change edist (dist p u) (dist p v) ≤ edist u v
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_dist_dist_le_right p u v)

omit [ChartedSpace E M] [IsManifold II ∞ M] [T2Space M] [PreconnectedSpace M] in
private lemma bump_sandwich (L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (h1 : L 1 = 1) (hpos : ∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (f b : M →ᵇ ℝ) (p : M) (ε B : ℝ)
    (h : ∀ u, |f u - f p| ≤ ε + B * (1 - b u)) :
    |L f - f p| ≤ ε + B * (1 - L b) := by
  let g : M →ᵇ ℝ := f - f p • (1 : M →ᵇ ℝ)
  let v : M →ᵇ ℝ := ε • (1 : M →ᵇ ℝ) + B • (1 - b)
  have hg (x : M) : g x = f x - f p := by simp [g]
  have hv (x : M) : v x = ε + B * (1 - b x) := by simp [v]
  have hl := hpos (v + g) (fun x => by
    change 0 ≤ v x + g x
    rw [hg, hv]
    linarith only [(abs_le.mp (h x)).1])
  have hu := hpos (v - g) (fun x => by
    change 0 ≤ v x - g x
    rw [hg, hv]
    exact sub_nonneg.mpr (abs_le.mp (h x)).2)
  simp only [g, v, map_add, map_sub, map_smul, smul_eq_mul, h1, mul_one] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl, hu]

omit [PreconnectedSpace M] in
private lemma moving_evaluation {a T B : ℝ} (ha : a < T) (hB : 0 ≤ B)
    (W : TopologicalSpace.Opens M) (p : M) (hp : p ∈ (W : Set M))
    (F : ℝ → (M →ᵇ ℝ) → ℝ) (f : ℝ → M →ᵇ ℝ)
    (hL : ∀ s ∈ Ioo a T, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, L 1 = 1 ∧
      (∀ b : M →ᵇ ℝ, (∀ x, 0 ≤ b x) → 0 ≤ L b) ∧ ∀ b, L b = F s b)
    (hb : ∀ b : M →ᵇ ℝ, HasCompactSupport b → tsupport (b : M → ℝ) ⊆ (W : Set M) →
      ContMDiff II 𝓘(ℝ) ∞ b → (∀ x, b x ∈ Icc (0 : ℝ) 1) → b p = 1 →
      Tendsto (fun s => F s b) (𝓝[<] T) (𝓝 1))
    (hd : ∀ s ∈ Ioo a T, ∀ u, |f s u - f s p| ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 p, ∀ᶠ s in 𝓝[<] T, ∀ u ∈ V, |f s u - f s p| ≤ ε) :
    Tendsto (fun t => F t (f t) - f t p) (𝓝[<] T) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V, hV, hv⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨O, hO, ho, hpo⟩ := mem_nhds_iff.mp (inter_mem hV (W.isOpen.mem_nhds hp))
  obtain ⟨χ, hχ, hs, ht, hr, he⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := II)
      isCompact_singleton ho (singleton_subset_iff.mpr hpo)
  let b : M →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup χ hχ.continuous 1
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]; exact (hr x).2)
  have h1 : b p = 1 := ((eventually_nhdsSet_iff_forall.mp he) p (mem_singleton p)).self_of_nhds
  have hlim := hb b hs (ht.trans (hO.trans inter_subset_right)) hχ hr h1
  have hsmall : Tendsto (fun s => B * (1 - F s b)) (𝓝[<] T) (𝓝 0) := by
    simpa using (hlim.const_sub 1).const_mul B
  filter_upwards [Ioo_mem_nhdsLT ha, hv, hsmall.eventually (gt_mem_nhds (half_pos hε))]
    with t hta hv' he'
  obtain ⟨L, hL1, hpos, hF⟩ := hL t hta
  rw [Real.dist_eq, sub_zero, ← hF]
  refine lt_of_le_of_lt (bump_sandwich L hL1 hpos (f t) b p (ε / 2) B ?_) ?_
  · intro u
    by_cases h : u ∈ O
    · exact (hv' u (hO h).1).trans (le_add_of_nonneg_right
        (mul_nonneg hB (sub_nonneg.mpr (hr u).2)))
    have hz : b u = 0 := image_eq_zero_of_notMem_tsupport (mt (@ht u) h)
    rw [hz, sub_zero, mul_one]
    exact (hd t hta u).trans (le_add_of_nonneg_left (half_pos hε).le)
  · rw [hF]
    linarith only [he']

/-- Start with the scalar evaluations, before selecting the limit metric.
Finiteness is available on each proper manifold before converting distances. -/
theorem native_physical_distance {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) :
    nativePhysicalDistanceContract S G j := by
  classical
  intro hG a T B W F P e unit Y ha hB hj hdiam hloc hL hb hprop
  let d (s : ℝ) (x y : G) := (e s (j x) (j y)).toReal
  choose! f hf he using fun s hs (z : G) =>
    distance_source (S.family.metric s) hB (hdiam s hs) (j z)
  let H (t : ℝ) (x : G) := F t (f t x)
  have hY (t) (ht : t ∈ Ioo a T) (z) : H t z ∈ Y t := ⟨f t z, hf t ht z, rfl⟩
  have hz (t) (_ : t ∈ Ioo a T) (z) : d t z z = 0 ∧ ∀ w, 0 ≤ d t z w :=
    ⟨by simp [d, e, riemannianEDistOf_self], fun _ => ENNReal.toReal_nonneg⟩
  have hv : ∀ s ∈ Ioo a T, ∀ g ∈ Y s, LipschitzWith 1 g ∧ ∀ x y : G, ∃ v : ℝ → ℝ,
      Tendsto v (𝓝[<] T) (𝓝 (dist (g x) (g y))) ∧ ∀ᶠ t in 𝓝[<] T, v t ≤ d t x y := by
    rintro s hs _ ⟨u, hu, rfl⟩
    obtain ⟨hl, hlim, hpr⟩ := hprop s hs u hu
    refine ⟨hl, fun x y => ⟨fun t => dist (P s t u (j x)) (P s t u (j y)),
      (hlim x).dist (hlim y), ?_⟩⟩
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    rw [dist_edist]
    exact ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) (hpr t ht _ _)
  have hm (x y : G) : Tendsto (fun t => H t x y - d t x y) (𝓝[<] T) (𝓝 0) := by
    have hosc (s) (hs : s ∈ Ioo a T) (u : M) (r : ℝ) (hr : 0 ≤ r)
        (h : e s (j y) u ≤ ENNReal.ofReal r) : |f s x u - f s x (j y)| ≤ r := by
      have he' := (hf s hs x (j y) u).trans h
      rw [edist_comm, edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hr] at he'
      exact he'
    have hw : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (j y),
        ∀ᶠ t in 𝓝[<] T, ∀ u ∈ V, |f t x u - f t x (j y)| ≤ ε := by
      intro ε hε
      obtain ⟨V, hV, hh⟩ := hloc y ε hε
      refine ⟨V, hV, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ha, hh] with t ht hv'
      exact fun u hu => hosc t ht u ε hε.le (hv' u hu)
    have hm' := moving_evaluation ha hB W (j y) (hj y) (fun t v => F t v y)
      (fun t => f t x) (fun s hs => hL s hs y) (hb y)
      (fun s hs u => hosc s hs u B hB (hdiam s hs _ _)) hw
    apply hm'.congr'
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact congrArg (H t x y - ·) (he t ht x (j y))
  obtain ⟨J, hJ, hj', hlim, hall, hor, hdual⟩ :=
    native_heat_distance G hG a T d Y H ha hY hz hv hm
  refine ⟨J, hJ, hj', ?_, fun s hs u hu => hall s hs _ ⟨u, hu, rfl⟩, ?_, hdual⟩
  · intro x y
    rw [edist_dist]
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim x y)).congr'
    exact Eventually.of_forall fun t => ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)
  · intro ε hε
    filter_upwards [Ioo_mem_nhdsLT ha, hor ε hε] with t ht hw
    intro x
    obtain ⟨z, hz'⟩ := hw x
    exact ⟨z, f t z, hf t ht z, he t ht z, hz'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_distance))

end DifferentialGeometry.PDE.RicciFlow
end
