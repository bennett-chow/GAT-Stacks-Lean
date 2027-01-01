import DifferentialGeometry.Geometry.Exponential.GaussLemma.Basic

/-!
# Short minimizing paths, including those with stops

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
Use the extended distance of the given metric throughout. A priori confinement
in a chart is not a hypothesis on the competing curve.
-/

noncomputable section
open Bundle Manifold Function Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff ENNReal

namespace ShortPaths

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M) (p : M)

/-- Radius measured at the center, not the norm of the model. -/
def radius (v : E) : ℝ := Real.sqrt (g.inner p v v)

/-- A positive bound from Qin's chart construction. -/
def bound : ℝ := metricCoerciveExpRadius g p

/-- The endpoint at time one, used below with a domain check. -/
def launch (v : E) : M := expMap g p (show TangentSpace I p from v)

/-- The norm used for length comes from the same metric. -/
def len (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  pathELength I γ a b

theorem positive : 0 < bound g p := metricCoerciveExpRadius_pos g p

variable {v w : E} {q : M} {r : ℝ}

theorem in_domain (hv : radius g p v < bound g p) :
    (show TangentSpace I p from v) ∈ expDomain g p ∧
    v ∈ (NormalCoordinates.normalChartAt g p).target := by
  have hu := norm_lt_expMapC2Radius_of_sqrt_inner_lt g p (x := v) hv
  exact ⟨mem_expDomain_of_norm_lt_radius g p hu, ball_subset_normalChartAt_target g p hu⟩

theorem recover (hv : radius g p v < bound g p) :
    NormalCoordinates.normalChartAt g p (launch g p v) = v := by
  have h := (in_domain g p hv).2
  have he : (NormalCoordinates.normalChartAt g p).symm v = launch g p v :=
    NormalCoordinates.normalChartAt_symm_apply g p h
  rw [← he]
  exact (NormalCoordinates.normalChartAt g p).right_inv h

theorem unique (hv : radius g p v < bound g p) (hw : radius g p w < bound g p)
    (h : launch g p v = launch g p w) : v = w := by
  exact (recover g p hv).symm.trans
    ((congrArg (NormalCoordinates.normalChartAt g p) h).trans (recover g p hw))

theorem distance (hv : radius g p v < bound g p) :
    riemannianEDistOf g p (launch g p v) = ENNReal.ofReal (radius g p v) :=
  edist_exp_eq_radius_of_metric g p hv

theorem reach (hq : riemannianEDistOf g p q < ENNReal.ofReal (bound g p)) :
    ∃! v : E, radius g p v < bound g p ∧ launch g p v = q := by
  have hf := ne_top_of_lt hq
  have hs := (ENNReal.lt_ofReal_iff_toReal_lt hf).mp hq
  obtain ⟨v, _, _, hd, he⟩ := metricBall_subset_normalBall_of_metric g p hf hs
  have hv : radius g p v < bound g p := hd.trans_lt hs
  exact ⟨v, ⟨hv, he.symm⟩, fun w hw => unique g p hw.1 hv (hw.2.trans he)⟩

theorem balls (hr : r ≤ bound g p) :
    BijOn (launch g p) {v | radius g p v < r}
      {y | riemannianEDistOf g p y < ENNReal.ofReal r} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    change radius g p v < r at hv
    change riemannianEDistOf g p (launch g p v) < ENNReal.ofReal r
    rw [distance g p (hv.trans_le hr)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Real.sqrt_nonneg _) hv)).mpr hv
  · intro v hv w hw he
    exact unique g p (lt_of_lt_of_le hv hr) (lt_of_lt_of_le hw hr) he
  · intro y hy
    change riemannianEDistOf g p y < ENNReal.ofReal r at hy
    obtain ⟨v, ⟨hv, rfl⟩, -⟩ := reach g p (hy.trans_le (ENNReal.ofReal_le_ofReal hr))
    rw [distance g p hv] at hy
    have h := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top).mp hy
    rw [ENNReal.toReal_ofReal (show 0 ≤ radius g p v from Real.sqrt_nonneg _)] at h
    exact ⟨v, h, rfl⟩

variable {γ : ℝ → M} {a b : ℝ}

theorem compare (hv : radius g p v < bound g p) (hab : a ≤ b)
    (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = p) (hb : γ b = launch g p v) :
    ENNReal.ofReal (radius g p v) ≤ len g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [← distance g p hv]
  exact riemannianEDist_le_pathELength (I := I) hγ ha hb hab

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem initial_bound (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = p) {t : ℝ}
    (ht : t ∈ Icc a b) : riemannianEDistOf g p (γ t) ≤ len g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h : riemannianEDist I p (γ t) ≤ pathELength I γ a t :=
    riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ha rfl ht.1
  apply h.trans
  change pathELength I γ a t ≤ pathELength I γ a b
  rw [← pathELength_add (I := I) (γ := γ) ht.1 ht.2]
  exact le_self_add

theorem confined (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = p)
    (hshort : len g γ a b < ENNReal.ofReal (bound g p)) :
    ∀ t ∈ Icc a b, γ t ∈ (NormalCoordinates.normalChartAt g p).source := by
  intro t ht
  have hlt := (initial_bound g p hγ ha ht).trans_lt hshort
  have hf := ne_top_of_lt hlt
  exact mem_normalChartAt_source_of_dist_of_metric g p hf
    ((ENNReal.lt_ofReal_iff_toReal_lt hf).mp hlt)

/-- A clock is allowed to stop, even along a nonconstant minimizing path. -/
def Clock (v : E) (γ : ℝ → M) (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  MonotoneOn φ (Icc a b) ∧ φ a = 0 ∧ φ b = 1 ∧
  ∀ t ∈ Icc a b, γ t = launch g p (φ t • v)

theorem rigidity (hv : radius g p v < bound g p) (hab : a < b)
    (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = p) (hb : γ b = launch g p v)
    (he : len g γ a b = ENNReal.ofReal (radius g p v)) :
    ∃ φ : ℝ → ℝ, Clock g p v γ a b φ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hn : IsMetricNorm (I := I) (M := M) g := by
    intro x w
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  have hshort : len g γ a b < ENNReal.ofReal (bound g p) := by
    rw [he]
    exact (ENNReal.ofReal_lt_ofReal_iff (positive g p)).mpr hv
  exact normalBall_radial_minimizer_equality g p hn (in_domain g p hv).2 hv
    hab hγ ha hb (confined g p hγ ha hshort) he

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem scaled (v : E) {s : ℝ} (hs : 0 ≤ s) :
    radius g p (s • v) = s * radius g p v := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  change Real.sqrt (B (s • v) (s • v)) = s * Real.sqrt (B v v)
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]

theorem along (hv : radius g p v < bound g p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (riemannianEDistOf g p (launch g p (s • v))).toReal = s * radius g p v := by
  have h : radius g p (s • v) < bound g p := by
    rw [scaled g p v hs.1]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2).trans_lt hv
  rw [distance g p h, ENNReal.toReal_ofReal (show 0 ≤ radius g p (s • v) from Real.sqrt_nonneg _),
    scaled g p v hs.1]

theorem clock_distance (hv : radius g p v < bound g p) {φ : ℝ → ℝ}
    (hφ : Clock g p v γ a b φ) {t : ℝ} (ht : t ∈ Icc a b) :
    (riemannianEDistOf g p (γ t)).toReal = φ t * radius g p v := by
  obtain ⟨hm, h0, h1, he⟩ := hφ
  have hab := ht.1.trans ht.2
  have hleft := hm (left_mem_Icc.mpr hab) ht ht.1
  have hright := hm ht (right_mem_Icc.mpr hab) ht.2
  rw [he t ht]
  exact along g p hv ⟨h0.symm.trans_le hleft, hright.trans_eq h1⟩

theorem running_length (hv : radius g p v < bound g p)
    (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = p) (hb : γ b = launch g p v)
    (he : len g γ a b = ENNReal.ofReal (radius g p v)) {φ : ℝ → ℝ}
    (hφ : Clock g p v γ a b φ) {t : ℝ} (ht : t ∈ Icc a b) :
    (len g γ a t).toReal = φ t * radius g p v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmin : riemannianEDist I (γ a) (γ b) = pathELength I γ a b := by
    rw [ha, hb]
    exact (distance g p hv).trans he.symm
  have hf : len g γ a b ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  have h := subArc_of_minimizer_is_minimizer hγ hmin hf le_rfl ht.1 ht.2
  rw [ha] at h
  exact (congrArg ENNReal.toReal h.symm).trans (clock_distance g p hv hφ ht)

theorem proportional (hv : radius g p v < bound g p) (hpos : 0 < radius g p v)
    (hγ : CMDiff[Icc (0 : ℝ) 1] 1 γ) (ha : γ 0 = p) (hb : γ 1 = launch g p v)
    (he : len g γ 0 1 = ENNReal.ofReal (radius g p v))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (len g γ 0 t).toReal = t * radius g p v) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = launch g p (t • v) := by
  obtain ⟨φ, hφ⟩ := rigidity g p hv zero_lt_one hγ ha hb he
  intro t ht
  have htφ : φ t = t := mul_right_cancel₀ hpos.ne'
    ((running_length g p hv hγ ha hb he hφ ht).symm.trans (hs t ht))
  rw [hφ.2.2.2 t ht, htφ]

end ShortPaths
