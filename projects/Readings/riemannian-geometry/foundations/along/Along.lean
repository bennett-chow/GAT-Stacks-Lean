import DifferentialGeometry.Geometry.Connection.MetricCompatibility.AlongCurve

/-!
# A field along a curve and a change of parameter

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. The main reparametrization
result only assumes differentiability at the chosen times. A new clock is
allowed to stop or run backwards.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace FieldsOnPaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {γ : ℝ → M} {t : ℝ} {a : ℝ → ℝ}

/-- The velocity is the differential evaluated on the unit parameter vector. -/
def velocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)

theorem velocity_comp (hγ : MDifferentiableAt 𝓘(ℝ) I γ (a t))
    (ha : DifferentiableAt ℝ a t) :
    velocity I (γ ∘ a) t = deriv a t • velocity I γ (a t) := by
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) a t :=
    mdifferentiableAt_iff_differentiableAt.mpr ha
  unfold velocity
  rw [mfderiv_comp t hγ hm, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  rw [← map_smul]
  congr 1
  change fderiv ℝ a t 1 = deriv a t • (1 : ℝ)
  rw [fderiv_apply_one_eq_deriv, smul_eq_mul, mul_one]

section BundleRules

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  (D : CovariantDerivative I F V)
  {Z W : ∀ s : ℝ, V (γ s)}

/-- Differentiability of the map into the total space at the marked time. -/
def AlongDiff (γ : ℝ → M) (Z : ∀ s, V (γ s)) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) t

/-- Covariant differentiation in the parameter on an open interval, evaluated locally. -/
def along (γ : ℝ → M) (Z : ∀ s, V (γ s)) (t : ℝ) : V (γ t) :=
  D.derivAlongWithin γ Z univ t

theorem components (hZ : AlongDiff (I := I) (F := F) γ Z t)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : γ t ∈ e.baseSet) :
    e.continuousLinearMapAt ℝ (γ t) (along D γ Z t) =
      deriv (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) t +
      D.connectionForm e (γ t) (velocity I γ t)
        (e.continuousLinearMapAt ℝ (γ t) (Z t)) := by
  unfold AlongDiff at hZ
  simpa only [along, velocity, derivWithin_univ, mfderivWithin_univ] using
    D.derivAlongWithin_coord e he (J := univ) (Z := Z) hZ.mdifferentiableWithinAt

theorem on_section {Y : ∀ p : M, V p}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hY : MDiffAt (T% Y) (γ t)) :
    along D γ (fun s => Y (γ s)) t = D Y (γ t) (velocity I γ t) := by
  simpa only [along, velocity, mfderivWithin_univ] using
    D.derivAlongWithin_section (J := univ) hγ.mdifferentiableWithinAt hY

theorem section_at_rest {Y : ∀ p : M, V p}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hY : MDiffAt (T% Y) (γ t))
    (h : velocity I γ t = 0) : along D γ (fun s => Y (γ s)) t = 0 := by
  rw [on_section D hγ hY, h, map_zero]

theorem at_rest (hZ : AlongDiff (I := I) (F := F) γ Z t) (h : velocity I γ t = 0)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : γ t ∈ e.baseSet) :
    e.continuousLinearMapAt ℝ (γ t) (along D γ Z t) =
      deriv (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) t := by
  rw [components D hZ e he, h, map_zero, zero_apply, add_zero]

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
theorem component_diff (hZ : AlongDiff (I := I) (F := F) γ Z t)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : γ t ∈ e.baseSet) :
    DifferentiableAt ℝ (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) t := by
  unfold AlongDiff at hZ
  have h := (e.mdifferentiableAt_totalSpace_iff I
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ
  apply mdifferentiableAt_iff_differentiableAt.mp
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with s hs
  exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)

theorem reparametrize (hγ : MDifferentiableAt 𝓘(ℝ) I γ (a t))
    (hZ : AlongDiff (I := I) (F := F) γ Z (a t)) (ha : DifferentiableAt ℝ a t) :
    along D (γ ∘ a) (fun s => Z (a s)) t = deriv a t • along D γ Z (a t) := by
  let e := trivializationAt F V (γ (a t))
  have he := FiberBundle.mem_baseSet_trivializationAt F V (γ (a t))
  have hc := component_diff hZ e he
  unfold along CovariantDerivative.derivAlongWithin
  simp only [mfderivWithin_univ, derivWithin_univ]
  change e.symmL ℝ (γ (a t))
    (deriv ((fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) ∘ a) t +
      D.connectionForm e (γ (a t)) (velocity I (γ ∘ a) t)
        (e.continuousLinearMapAt ℝ (γ (a t)) (Z (a t)))) = _
  rw [deriv.scomp t hc ha, velocity_comp hγ ha, map_smul, smul_apply,
    ← smul_add, map_smul]
  rfl

theorem reparametrize_stop (hγ : MDifferentiableAt 𝓘(ℝ) I γ (a t))
    (hZ : AlongDiff (I := I) (F := F) γ Z (a t)) (ha : DifferentiableAt ℝ a t)
    (h : deriv a t = 0) :
    along D (γ ∘ a) (fun s => Z (a s)) t = 0 := by
  rw [reparametrize D hγ hZ ha, h, zero_smul]

theorem reparametrize_iff (hγ : MDifferentiableAt 𝓘(ℝ) I γ (a t))
    (hZ : AlongDiff (I := I) (F := F) γ Z (a t)) (ha : DifferentiableAt ℝ a t)
    (h : deriv a t ≠ 0) :
    along D (γ ∘ a) (fun s => Z (a s)) t = 0 ↔ along D γ Z (a t) = 0 := by
  rw [reparametrize D hγ hZ ha, smul_eq_zero, or_iff_right h]

theorem add (hZ : AlongDiff (I := I) (F := F) γ Z t) (hW : AlongDiff (I := I) (F := F) γ W t) :
    along D γ (fun s => Z s + W s) t = along D γ Z t + along D γ W t := by
  let e := trivializationAt F V (γ t)
  have he := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
  have hz := component_diff hZ e he
  have hw := component_diff hW e he
  unfold along CovariantDerivative.derivAlongWithin
  simp only [mfderivWithin_univ, derivWithin_univ, map_add]
  rw [deriv_fun_add hz hw, map_add]
  abel

theorem product (hZ : AlongDiff (I := I) (F := F) γ Z t) (ha : DifferentiableAt ℝ a t) :
    along D γ (fun s => a s • Z s) t =
      deriv a t • Z t + a t • along D γ Z t := by
  let e := trivializationAt F V (γ t)
  have he := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
  have hz := component_diff hZ e he
  unfold along CovariantDerivative.derivAlongWithin
  simp only [mfderivWithin_univ, derivWithin_univ, map_smul]
  rw [deriv_fun_smul ha hz, add_right_comm, ← smul_add, map_add, map_smul, map_smul,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ he, add_comm]

end BundleRules

section MetricRules

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I 1 F V]
  {D : CovariantDerivative I F V} {Z W : ∀ s : ℝ, V (γ s)}

theorem inner_rule (hD : D.IsMetricCompatible)
    (hZ : AlongDiff (I := I) (F := F) γ Z t) (hW : AlongDiff (I := I) (F := F) γ W t) :
    deriv (fun s => inner ℝ (Z s) (W s)) t =
      inner ℝ (along D γ Z t) (W t) + inner ℝ (Z t) (along D γ W t) := by
  unfold AlongDiff at hZ hW
  simpa only [along, derivWithin_univ] using
    hD.derivAlongWithin_inner (J := univ) (Z := Z) (W := W)
      hZ.mdifferentiableWithinAt hW.mdifferentiableWithinAt

theorem length_rate (hD : D.IsMetricCompatible) (hZ : AlongDiff (I := I) (F := F) γ Z t) :
    deriv (fun s => inner ℝ (Z s) (Z s)) t = 2 * inner ℝ (along D γ Z t) (Z t) := by
  rw [inner_rule hD hZ hZ, real_inner_comm (Z t), two_mul]

theorem constant_pairing (hD : D.IsMetricCompatible)
    {J : Set ℝ} (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, W s⟩ : TotalSpace F V)) J)
    (hz : ∀ u ∈ J, D.derivAlongWithin γ Z J u = 0)
    (hw : ∀ u ∈ J, D.derivAlongWithin γ W J u = 0)
    {s : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    inner ℝ (Z s) (W s) = inner ℝ (Z t) (W t) :=
  hD.inner_eq_of_parallel hJ hZ hW hz hw hs ht

end MetricRules

end FieldsOnPaths
