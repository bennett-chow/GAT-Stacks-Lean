import Continuation.SignatureOriginalCurvature.CurvatureSlots

/-! The original operation freezing the tail of a covariant tensor. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

def metricTraceInput {x : M} {s : ℕ}
    (X Y : TangentSpace I x) (tail : Fin s -> TangentSpace I x) :
    Fin (s + 2) -> TangentSpace I x :=
  Fin.cases X (Fin.cases Y tail)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem metricTraceInput_update_first {x : M} {s : ℕ}
    (v : Fin 2 -> TangentSpace I x) (tail : Fin s -> TangentSpace I x)
    (X : TangentSpace I x) :
    metricTraceInput (I := I) X (v 1) tail =
      Function.update (metricTraceInput (I := I) (v 0) (v 1) tail)
        (0 : Fin (s + 2)) X := by
  funext a
  rcases Fin.eq_zero_or_eq_succ a with h | ⟨b, rfl⟩
  · subst h
    simp [metricTraceInput, Function.update]
  · simp [metricTraceInput, Function.update]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem metricTraceInput_update_second {x : M} {s : ℕ}
    (v : Fin 2 -> TangentSpace I x) (tail : Fin s -> TangentSpace I x)
    (Y : TangentSpace I x) :
    metricTraceInput (I := I) (v 0) Y tail =
      Function.update (metricTraceInput (I := I) (v 0) (v 1) tail)
        (1 : Fin (s + 2)) Y := by
  funext a
  rcases Fin.eq_zero_or_eq_succ a with h | ⟨b, rfl⟩
  · subst h
    simp [metricTraceInput, Function.update]
  · rcases Fin.eq_zero_or_eq_succ b with hb | ⟨c, rfl⟩
    · subst hb
      exact rfl
    · have hne : (c.succ.succ : Fin (s + 2)) ≠ (1 : Fin (s + 2)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp [metricTraceInput, Function.update, hne]

omit [FiniteDimensional ℝ E] in
theorem exists_freezeFirstTwo0S {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    ∃ B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x,
      ∀ X Y : TangentSpace I x,
        B (vec2 (I := I) X Y) = T (metricTraceInput (I := I) X Y tail) := by
  classical
  let Traw :
      ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => TangentSpace I x) Real :=
    (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) (s + 2) x) T
  let L : MultilinearMap Real (fun _ : Fin 2 => TangentSpace I x) Real :=
    { toFun := fun v => Traw (metricTraceInput (I := I) (v 0) (v 1) tail)
      map_update_add' := by
        intro _ v i X Y
        fin_cases i
        · have h :=
            Traw.map_update_add (metricTraceInput (I := I) (v 0) (v 1) tail)
              (0 : Fin (s + 2)) X Y
          rw [← metricTraceInput_update_first (I := I) v tail (X + Y),
            ← metricTraceInput_update_first (I := I) v tail X,
            ← metricTraceInput_update_first (I := I) v tail Y] at h
          simpa [Function.update] using h
        · have h :=
            Traw.map_update_add (metricTraceInput (I := I) (v 0) (v 1) tail)
              (1 : Fin (s + 2)) X Y
          rw [← metricTraceInput_update_second (I := I) v tail (X + Y),
            ← metricTraceInput_update_second (I := I) v tail X,
            ← metricTraceInput_update_second (I := I) v tail Y] at h
          simpa [Function.update] using h
      map_update_smul' := by
        intro _ v i c X
        fin_cases i
        · have h :=
            Traw.map_update_smul (metricTraceInput (I := I) (v 0) (v 1) tail)
              (0 : Fin (s + 2)) c X
          rw [← metricTraceInput_update_first (I := I) v tail (c • X),
            ← metricTraceInput_update_first (I := I) v tail X] at h
          simpa [Function.update] using h
        · have h :=
            Traw.map_update_smul (metricTraceInput (I := I) (v 0) (v 1) tail)
              (1 : Fin (s + 2)) c X
          rw [← metricTraceInput_update_second (I := I) v tail (c • X),
            ← metricTraceInput_update_second (I := I) v tail X] at h
          simpa [Function.update] using h }
  let C : Real := ‖Traw‖ * ∏ a : Fin s, ‖tail a‖
  have hbound :
      ∀ v : Fin 2 -> TangentSpace I x, ‖L v‖ ≤ C * ∏ i : Fin 2, ‖v i‖ := by
    intro v
    have hT := Traw.le_opNorm (metricTraceInput (I := I) (v 0) (v 1) tail)
    have hprod :
        (∏ a : Fin (s + 2), ‖metricTraceInput (I := I) (v 0) (v 1) tail a‖)
          = ‖v 0‖ * ‖v 1‖ * ∏ a : Fin s, ‖tail a‖ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [metricTraceInput, Fin.cases_zero, Fin.cases_succ]
      ring
    have hprod2 : (∏ i : Fin 2, ‖v i‖) = ‖v 0‖ * ‖v 1‖ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp
    calc
      ‖L v‖
          ≤ ‖Traw‖ * (∏ a : Fin (s + 2),
              ‖metricTraceInput (I := I) (v 0) (v 1) tail a‖) := hT
      _ = C * ∏ i : Fin 2, ‖v i‖ := by
        rw [hprod, hprod2]
        simp [C]
        ring
  let Braw : ContinuousMultilinearMap Real (fun _ : Fin 2 => TangentSpace I x) Real :=
    L.mkContinuous C hbound
  refine ⟨(tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 2 x).symm
    Braw, ?_⟩
  intro X Y
  change Braw (vec2 (I := I) X Y) =
    Traw (metricTraceInput (I := I) X Y tail)
  change L (vec2 (I := I) X Y) =
    Traw (metricTraceInput (I := I) X Y tail)
  simp [L, DifferentialGeometry.Geometry.Curvature.vec2]

def freezeFirstTwo0S {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  Classical.choose (exists_freezeFirstTwo0S (I := I) T tail)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem freezeFirstTwo0S_apply {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) (X Y : TangentSpace I x) :
    freezeFirstTwo0S (I := I) T tail (vec2 (I := I) X Y) =
      T (metricTraceInput (I := I) X Y tail) := by
  exact Classical.choose_spec (exists_freezeFirstTwo0S (I := I) T tail) X Y

end DifferentialGeometry.Geometry.Operator
