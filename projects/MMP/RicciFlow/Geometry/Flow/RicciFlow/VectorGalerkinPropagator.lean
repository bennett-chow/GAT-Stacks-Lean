/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinStability

/-!
# Native two-time finite vector propagators

The propagator acts on one fixed finite coefficient space. Genuine real-time solution lifts
identify it with the native completed-input evolution after translating the start time.
Closed-slab uniqueness gives the cocycle. Physical estimates retain the initial physical mass;
a separate fixed-trial coefficient bound is uniform over both start and end times.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (S : SolutionOn (I := I) (M := M) D)
  (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))

/-- The actual reversed finite vector equation on an absolute-time slab, with right derivatives
    at the initial endpoint and no derivative obligation at the terminal endpoint. -/
def IsReversedVectorGalerkinBetween (c s T : ℝ) (γ : ℝ → V) : Prop :=
  ContinuousOn γ (Icc s T) ∧
  ∀ t ∈ Ico s T, ∃ w : V,
    HasDerivWithinAt γ w (Ici s) t ∧
    ∀ z : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w z +
      vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) z = 0

variable {S J hJ} {c s r T B : ℝ} {γ : ℝ → V}

/-- Restarting an actual solution later restricts its interval and right derivative domain. -/
theorem IsReversedVectorGalerkinBetween.restrict_start
    (hγ : IsReversedVectorGalerkinBetween S J hJ c s T γ) (hsr : s ≤ r) :
    IsReversedVectorGalerkinBetween S J hJ c r T γ := by
  refine ⟨hγ.1.mono (Icc_subset_Icc hsr le_rfl), ?_⟩
  intro t ht
  obtain ⟨w, hw, he⟩ := hγ.2 t ⟨hsr.trans ht.1, ht.2⟩
  exact ⟨w, hw.mono (Ici_subset_Ici.mpr hsr), he⟩

/-- Translation to elapsed time preserves the actual finite equation and its one-sided domain. -/
theorem IsReversedVectorGalerkinBetween.to_elapsed
    (hγ : IsReversedVectorGalerkinBetween S J hJ c s T γ) :
    IsReversedVectorGalerkinOn S J hJ (c - s) (T - s) (fun τ => γ (s + τ)) := by
  refine ⟨hγ.1.comp (continuous_const.add continuous_id).continuousOn ?_, ?_⟩
  · intro τ hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ
    obtain ⟨w, hw, he⟩ := hγ.2 (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨w, ?_, ?_⟩
    · have hc := hw.scomp τ ((hasDerivAt_id τ).const_add s).hasDerivWithinAt
        (show MapsTo (fun x : ℝ => s + x) (Ici 0) (Ici s) from
          fun x hx => by
            change 0 ≤ x at hx
            change s ≤ s + x
            linarith)
      simpa only [Function.comp_def, one_smul] using hc
    · have htime : (c - s) - τ = c - (s + τ) := by ring
      simpa only [htime] using he

/-- An elapsed-time actual solution gives an absolute-time lift after translating its argument. -/
theorem IsReversedVectorGalerkinOn.to_absolute
    (hγ : IsReversedVectorGalerkinOn S J hJ (c - s) (T - s) γ) :
    IsReversedVectorGalerkinBetween S J hJ c s T (fun t => γ (t - s)) := by
  refine ⟨hγ.1.comp (continuous_id.sub continuous_const).continuousOn ?_, ?_⟩
  · intro t ht
    exact ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  · intro t ht
    obtain ⟨w, hw, he⟩ := hγ.2 (t - s) ⟨sub_nonneg.mpr ht.1,
      sub_lt_sub_right ht.2 s⟩
    refine ⟨w, ?_, ?_⟩
    · have hc := hw.scomp t ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
        (show MapsTo (fun x : ℝ => x - s) (Ici s) (Ici 0) from
          fun x hx => by
            change s ≤ x at hx
            change 0 ≤ x - s
            exact sub_nonneg.mpr hx)
      simpa only [Function.comp_def, one_smul, id_eq] using hc
    · have htime : (c - s) - (t - s) = c - t := by ring
      simpa only [htime] using he

private theorem shifted_regular (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hs : 0 ≤ s) : ∀ τ ∈ Icc (0 : ℝ) (T - s), (c - s) - τ ∈ D.regular := by
  intro τ hτ
  have ht : s + τ ∈ Icc (0 : ℝ) T := ⟨add_nonneg hs hτ.1, by linarith [hτ.2]⟩
  have he : (c - s) - τ = c - (s + τ) := by ring
  rw [he]
  exact hreg _ ht

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem shifted_scalar (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -B ≤ metricScalarAt (S.family.metric (c - t)) x) (hs : 0 ≤ s) :
    ∀ τ ∈ Ico (0 : ℝ) (T - s), ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric ((c - s) - τ)) x := by
  intro τ hτ x
  have ht : s + τ ∈ Ico (0 : ℝ) T := ⟨add_nonneg hs hτ.1, by linarith [hτ.2]⟩
  have he : (c - s) - τ = c - (s + τ) := by ring
  rw [he]
  exact hscalar _ ht x

/-- Actual absolute-time solutions with the same initial coefficient agree on the closed slab. -/
theorem reversed_vectorGalerkin_between_eqOn_of_initial_eq (hS : IsSolutionOn S)
    (hJi : Function.Injective J) (hs : 0 ≤ s)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    {δ : ℝ → V} (hγ : IsReversedVectorGalerkinBetween S J hJ c s T γ)
    (hδ : IsReversedVectorGalerkinBetween S J hJ c s T δ) (h0 : γ s = δ s) :
    EqOn γ δ (Icc s T) := by
  have he := reversed_vectorGalerkin_eqOn_of_initial_eq hS hJi
    (shifted_regular hreg hs) (shifted_scalar hscalar hs) hγ.to_elapsed hδ.to_elapsed
    (by simpa only [add_zero] using h0)
  intro t ht
  have ht' : t - s ∈ Icc (0 : ℝ) (T - s) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  simpa only [add_sub_cancel] using he ht'

/-- An actual absolute-time finite solution has the physical mass and integrated gradient bounds
    with its own initial mass and elapsed time. The time integral is first proved integrable. -/
theorem IsReversedVectorGalerkinBetween.energy_bounds (hS : IsSolutionOn S)
    (hs : 0 ≤ s) (hsT : s ≤ T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hγ : IsReversedVectorGalerkinBetween S J hJ c s T γ) :
    (∀ t ∈ Icc s T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤
        vectorGalerkinMass (S.family.metric (c - s)) J hJ (γ s) (γ s) *
          Real.exp (B * (t - s))) ∧
    IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) volume s T ∧
    ∀ t ∈ Icc s T,
      2 * (∫ τ in s..t,
        vectorDirichletForm (S.family.metric (c - τ)) J hJ (γ τ) (γ τ)) ≤
        vectorGalerkinMass (S.family.metric (c - s)) J hJ (γ s) (γ s) *
          (1 + max B 0 * (t - s) * Real.exp (max B 0 * (t - s))) := by
  have hsol := hγ.to_elapsed
  have hm := reversed_vectorGalerkin_mass_bound S hS J hJ (shifted_regular hreg hs)
    (fun τ => γ (s + τ)) hsol.1 hsol.2 (shifted_scalar hscalar hs)
  obtain ⟨hi, he⟩ := reversed_vectorGalerkin_integrated_energy_bound S hS J hJ
    (sub_nonneg.mpr hsT) (shifted_regular hreg hs)
    (fun τ => γ (s + τ)) hsol.1 hsol.2 (shifted_scalar hscalar hs)
  have htime (τ : ℝ) : (c - s) - τ = c - (s + τ) := by ring
  let H : ℝ → ℝ := fun t =>
    vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)
  have hi' : IntervalIntegrable (fun τ => H (s + τ)) volume 0 (T - s) := by
    simpa only [htime] using hi
  have hiabs : IntervalIntegrable H volume s T := by
    simpa only [zero_add, sub_add_cancel, add_sub_cancel] using hi'.comp_sub_right s
  refine ⟨?_, hiabs, ?_⟩
  · intro t ht
    simpa only [htime, add_sub_cancel, add_zero] using
      hm (t - s) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  · intro t ht
    have hb := he (t - s) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
    simp only [htime, add_zero] at hb
    change 2 * (∫ τ in (0 : ℝ)..(t - s), H (s + τ)) ≤ _ at hb
    rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] at hb
    exact hb

variable (S J hJ) (hS : IsSolutionOn S) (hJi : Function.Injective J)
  (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
  (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -B ≤ metricScalarAt (S.family.metric (c - t)) x)

/-- A genuine real-time lift starting with a finite coefficient at any point of the slab.
    The terminal start is represented by a constant path on its singleton slab. -/
def vectorGalerkinPropagatorPath (s : Icc (0 : ℝ) T) (v : V) : ℝ → V :=
  if hs : (s : ℝ) < T then
    fun t => vectorGalerkinPath S J hJ hS hJi (sub_pos.mpr hs)
      (shifted_regular hreg s.property.1) (shifted_scalar hscalar s.property.1)
      (vectorCoreToL2 (S.family.metric (c - s)) J hJ v) (t - s)
  else fun _ => v

/-- The native two-time propagator on the fixed finite coefficient space. -/
def vectorGalerkinPropagator (s : Icc (0 : ℝ) T) (t : Icc (s : ℝ) T) : V →L[ℝ] V :=
  if hs : (s : ℝ) < T then
    (vectorGalerkinEvolution S J hJ hS hJi (sub_pos.mpr hs)
      (shifted_regular hreg s.property.1) (shifted_scalar hscalar s.property.1)
      ⟨(t : ℝ) - s, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 s⟩).comp
        (vectorCoreToL2 (S.family.metric (c - s)) J hJ)
  else ContinuousLinearMap.id ℝ V

/-- The lift starts at precisely the prescribed finite coefficient. -/
theorem vectorGalerkinPropagatorPath_initial (s : Icc (0 : ℝ) T) (v : V) :
    vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v s = v := by
  unfold vectorGalerkinPropagatorPath
  split_ifs with hs
  · dsimp only
    rw [sub_self, vectorGalerkinPath_initial, vectorL2ProjectionCoeff_on_range]
  · rfl

/-- Every starting time, including the terminal one, has an actual absolute-time finite solution. -/
theorem vectorGalerkinPropagatorPath_isSolution (s : Icc (0 : ℝ) T) (v : V) :
    IsReversedVectorGalerkinBetween S J hJ c s T
      (vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v) := by
  unfold vectorGalerkinPropagatorPath
  split_ifs with hs
  · exact (vectorGalerkinPath_isSolution S J hJ hS hJi (sub_pos.mpr hs)
      (shifted_regular hreg s.property.1) (shifted_scalar hscalar s.property.1)
      (vectorCoreToL2 (S.family.metric (c - s)) J hJ v)).to_absolute
  · refine ⟨continuousOn_const, ?_⟩
    intro t ht
    exact (by linarith [s.property.2, ht.1, ht.2] : False).elim

/-- The continuous linear propagator agrees with its actual real-time lift on the closed slab. -/
theorem vectorGalerkinPropagator_apply (s : Icc (0 : ℝ) T) (t : Icc (s : ℝ) T) (v : V) :
    vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s t v =
      vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v t := by
  unfold vectorGalerkinPropagator vectorGalerkinPropagatorPath
  split_ifs <;> rfl

/-- The diagonal propagator is the identity, including at the terminal endpoint. -/
theorem vectorGalerkinPropagator_diagonal (s : Icc (0 : ℝ) T) :
    vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s
      ⟨s, le_rfl, s.property.2⟩ = ContinuousLinearMap.id ℝ V := by
  ext v
  rw [vectorGalerkinPropagator_apply, vectorGalerkinPropagatorPath_initial]
  rfl

/-- Any actual finite solution with the prescribed initial coefficient equals the lift
    on its closed slab. -/
theorem vectorGalerkinPropagatorPath_eqOn (s : Icc (0 : ℝ) T) (v : V)
    (hγ : IsReversedVectorGalerkinBetween S J hJ c s T γ) (hγs : γ s = v) :
    EqOn γ (vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v)
      (Icc (s : ℝ) T) :=
  reversed_vectorGalerkin_between_eqOn_of_initial_eq hS hJi s.property.1 hreg hscalar hγ
    (vectorGalerkinPropagatorPath_isSolution S J hJ hS hJi hreg hscalar s v)
    (hγs.trans (vectorGalerkinPropagatorPath_initial S J hJ hS hJi hreg hscalar s v).symm)

/-- Restarting the native finite solution composes propagators in the same coefficient space. -/
theorem vectorGalerkinPropagator_cocycle (s r t : Icc (0 : ℝ) T)
    (hsr : (s : ℝ) ≤ r) (hrt : (r : ℝ) ≤ t) :
    (vectorGalerkinPropagator S J hJ hS hJi hreg hscalar r ⟨t, hrt, t.property.2⟩).comp
        (vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s ⟨r, hsr, r.property.2⟩) =
      vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s
        ⟨t, hsr.trans hrt, t.property.2⟩ := by
  ext v
  change vectorGalerkinPropagator S J hJ hS hJi hreg hscalar r ⟨t, hrt, t.property.2⟩
      (vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s ⟨r, hsr, r.property.2⟩ v) = _
  rw [vectorGalerkinPropagator_apply, vectorGalerkinPropagator_apply,
    vectorGalerkinPropagator_apply]
  exact (vectorGalerkinPropagatorPath_eqOn S J hJ hS hJi hreg hscalar r
    (vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v r)
    ((vectorGalerkinPropagatorPath_isSolution S J hJ hS hJi hreg hscalar s v).restrict_start hsr)
    rfl ⟨hrt, t.property.2⟩).symm

/-- Before the terminal start, the propagator is exactly native evolution after native embedding. -/
theorem vectorGalerkinPropagator_eq_evolution (s : Icc (0 : ℝ) T) (hs : (s : ℝ) < T)
    (t : Icc (s : ℝ) T) :
    vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s t =
      (vectorGalerkinEvolution S J hJ hS hJi (sub_pos.mpr hs)
        (shifted_regular hreg s.property.1) (shifted_scalar hscalar s.property.1)
        ⟨(t : ℝ) - s, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 s⟩).comp
          (vectorCoreToL2 (S.family.metric (c - s)) J hJ) := by
  unfold vectorGalerkinPropagator
  rw [dite_eq_left hs]

/-- On its closed slab the lift agrees with the translated native completed-input solution. -/
theorem vectorGalerkinPropagatorPath_eqOn_path (s : Icc (0 : ℝ) T) (hs : (s : ℝ) < T)
    (v : V) :
    EqOn (vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v)
      (fun t => vectorGalerkinPath S J hJ hS hJi (sub_pos.mpr hs)
        (shifted_regular hreg s.property.1) (shifted_scalar hscalar s.property.1)
        (vectorCoreToL2 (S.family.metric (c - s)) J hJ v) (t - s)) (Icc (s : ℝ) T) := by
  unfold vectorGalerkinPropagatorPath
  rw [dite_eq_left hs]
  exact fun _ _ => rfl

/-- Propagator lifts satisfy the initial-physical-mass and elapsed-time gradient bounds. -/
theorem vectorGalerkinPropagatorPath_energy_bounds (s : Icc (0 : ℝ) T) (v : V) :
    let F := vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v
    (∀ t ∈ Icc (s : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (F t) (F t) ≤
        vectorGalerkinMass (S.family.metric (c - s)) J hJ v v * Real.exp (B * (t - s))) ∧
    IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (F t) (F t)) volume (s : ℝ) T ∧
    ∀ t ∈ Icc (s : ℝ) T,
      2 * (∫ τ in (s : ℝ)..t,
        vectorDirichletForm (S.family.metric (c - τ)) J hJ (F τ) (F τ)) ≤
        vectorGalerkinMass (S.family.metric (c - s)) J hJ v v *
          (1 + max B 0 * (t - s) * Real.exp (max B 0 * (t - s))) := by
  simpa only [vectorGalerkinPropagatorPath_initial] using
    IsReversedVectorGalerkinBetween.energy_bounds hS s.property.1 s.property.2 hreg hscalar
      (vectorGalerkinPropagatorPath_isSolution S J hJ hS hJi hreg hscalar s v)

/-- A single coefficient bound controls all start and end times for the fixed native trial.
    Lower coercivity and upper mass bounds use the same compact metric-time image. -/
theorem vectorGalerkinPropagator_exists_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Icc (0 : ℝ) T) (t : Icc (s : ℝ) T) (v : V),
      ‖vectorGalerkinPropagator S J hJ hS hJi hreg hscalar s t v‖ ≤ C * ‖v‖ := by
  let K := (fun t : ℝ => c - t) '' Icc (0 : ℝ) T
  have hcompact : IsCompact K := isCompact_Icc.image (continuous_const.sub continuous_id)
  have hKreg : K ⊆ D.regular := by
    rintro _ ⟨t, ht, rfl⟩
    exact hreg t ht
  obtain ⟨α, hα, hcoercive⟩ := exists_pos_mul_norm_sq_le_vectorGalerkinMass
    (G := S.family) hS.smoothMetric hcompact hKreg J hJ hJi
  let : SeminormedAddGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup
  obtain ⟨b, hb⟩ := hcompact.exists_bound_of_continuousOn
    (f := fun t => vectorGalerkinMass (S.family.metric t) J hJ)
    (vectorGalerkinMass_continuousOn (G := S.family) hS.smoothMetric hKreg J hJ)
  let β := max b 1
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hupper (t : ℝ) (ht : t ∈ K) (v : V) :
      vectorGalerkinMass (S.family.metric t) J hJ v v ≤ β * ‖v‖ ^ 2 := by
    let m := vectorGalerkinMass (S.family.metric t) J hJ
    calc
      m v v ≤ ‖m v v‖ := le_abs_self _
      _ ≤ ‖m v‖ * ‖v‖ := (m v).le_opNorm v
      _ ≤ (‖m‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (m.le_opNorm v) (norm_nonneg _)
      _ ≤ β * ‖v‖ ^ 2 := by
        have hmb : ‖m‖ ≤ β := (hb t ht).trans (le_max_left b 1)
        nlinarith [mul_le_mul_of_nonneg_right hmb (sq_nonneg ‖v‖)]
  let C := Real.sqrt (β * Real.exp (max B 0 * T) / α)
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos (mul_pos hβ (Real.exp_pos _)) hα)
  have hCsq : C ^ 2 = β * Real.exp (max B 0 * T) / α :=
    Real.sq_sqrt (div_pos (mul_pos hβ (Real.exp_pos _)) hα).le
  refine ⟨C, hC, ?_⟩
  intro s t v
  rw [vectorGalerkinPropagator_apply]
  have hc := hcoercive (c - t) ⟨t, ⟨s.property.1.trans t.property.1, t.property.2⟩, rfl⟩
    (vectorGalerkinPropagatorPath S J hJ hS hJi hreg hscalar s v t)
  have hm := (vectorGalerkinPropagatorPath_energy_bounds S J hJ hS hJi hreg hscalar s v).1
    t t.property
  have hu := hupper (c - s) ⟨s, s.property, rfl⟩ v
  have he : Real.exp (B * ((t : ℝ) - s)) ≤ Real.exp (max B 0 * T) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (sub_nonneg.mpr t.property.1)).trans
        (mul_le_mul_of_nonneg_left (by linarith [s.property.1, t.property.2])
          (le_max_right B 0))
  have hbound := hc.trans (hm.trans ((mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hβ.le (sq_nonneg ‖v‖)))))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
  rw [mul_pow, hCsq, div_mul_eq_mul_div]
  apply (le_div_iff₀ hα).2
  nlinarith [hbound]

end DifferentialGeometry.PDE.RicciFlow
end
