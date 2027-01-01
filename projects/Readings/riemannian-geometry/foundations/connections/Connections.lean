import DifferentialGeometry.Geometry.Connection.ConnectionForm

/-!
# Reading covariant derivatives in a frame

We use Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. The pointwise results apply
to differentiable sections. They do not specify the action of a total Lean function
on nondifferentiable sections.
-/

noncomputable section
open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace FrameConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

variable (D L : CovariantDerivative I F V) {p : M} {Y Z : ∀ x, V x}

theorem linear_direction (Y : ∀ x, V x) (v w : TangentSpace I p) (a : ℝ) :
    D Y p (a • v + w) = a • D Y p v + D Y p w := by
  rw [map_add, map_smul]

theorem additive (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (hz : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) p) (v : TangentSpace I p) :
    D (Y + Z) p v = D Y p v + D Z p v := by
  rw [D.isCovariantDerivativeOnUniv.add hy hz]
  rfl

theorem product {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) (v : TangentSpace I p) :
    D (f • Y) p v = f p • D Y p v + mvfderiv I f p v • Y p := by
  rw [D.isCovariantDerivativeOnUniv.leibniz hy hf]
  rfl

theorem local_rule (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (hz : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) p)
    (he : ∀ᶠ x in 𝓝 p, Y x = Z x) : D Y p = D Z p :=
  D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hy hz univ_mem he

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

section Frame

variable (e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

theorem components (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) (v : TangentSpace I p) :
    e.continuousLinearMapAt ℝ p (D Y p v) =
      mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Y x)) p v +
      D.connectionForm e p v (e.continuousLinearMapAt ℝ p (Y p)) :=
  D.covariant_derivative_coord e hp hy v

theorem vector_formula (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) (v : TangentSpace I p) :
    D Y p v = e.symmL ℝ p
      (mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Y x)) p v +
        D.connectionForm e p v (e.continuousLinearMapAt ℝ p (Y p))) := by
  rw [← components D e hp hy v, e.symmL_continuousLinearMapAt hp]

theorem directional_data (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (hz : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) p)
    (h : Y p = Z p) (v : TangentSpace I p) :
    D Y p v = D Z p v ↔
      mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Y x)) p v =
        mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Z x)) p v := by
  constructor
  · intro he
    have ha := congrArg (e.continuousLinearMapAt ℝ p) he
    rw [components D e hp hy v, components D e hp hz v, h] at ha
    exact add_right_cancel ha
  · intro he
    rw [vector_formula D e hp hy v, vector_formula D e hp hz v, he, h]

theorem first_jet (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (hz : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) p)
    (h : Y p = Z p)
    (hd : mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Y x)) p =
      mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Z x)) p) :
    D Y p = D Z p := by
  apply ContinuousLinearMap.ext
  intro v
  exact (directional_data D e hp hy hz h v).mpr (by rw [hd])

theorem parallel_at (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) (v : TangentSpace I p) :
    D Y p v = 0 ↔
      mvfderiv I (fun x => e.continuousLinearMapAt ℝ x (Y x)) p v =
        -D.connectionForm e p v (e.continuousLinearMapAt ℝ p (Y p)) := by
  rw [← add_eq_zero_iff_eq_neg, ← components D e hp hy v]
  refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  have he := congrArg (e.symmL ℝ p) h
  rwa [e.symmL_continuousLinearMapAt hp, map_zero] at he

theorem change (hp : p ∈ e.baseSet) (hp' : p ∈ e'.baseSet)
    (v : TangentSpace I p) (c : F) :
    D.connectionForm e' p v c = (e'.coordChangeL ℝ e p).symm
      (mvfderiv I (fun x => e'.coordChangeL ℝ e x c) p v +
        D.connectionForm e p v (e'.coordChangeL ℝ e p c)) := by
  rw [← D.connectionForm_coordChange e e' hp hp', ContinuousLinearEquiv.symm_apply_apply]

theorem tensor_change (hp : p ∈ e.baseSet) (hp' : p ∈ e'.baseSet)
    (v : TangentSpace I p) (c : F) :
    e'.coordChangeL ℝ e p (D.connectionForm e' p v c - L.connectionForm e' p v c) =
      D.connectionForm e p v (e'.coordChangeL ℝ e p c) -
        L.connectionForm e p v (e'.coordChangeL ℝ e p c) := by
  rw [map_sub, D.connectionForm_coordChange e e' hp hp',
    L.connectionForm_coordChange e e' hp hp', add_sub_add_left_eq_sub]

theorem compare (hp : p ∈ e.baseSet)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) (v : TangentSpace I p) :
    e.continuousLinearMapAt ℝ p (D Y p v - L Y p v) =
      D.connectionForm e p v (e.continuousLinearMapAt ℝ p (Y p)) -
        L.connectionForm e p v (e.continuousLinearMapAt ℝ p (Y p)) := by
  rw [map_sub, components D e hp hy v, components L e hp hy v, add_sub_add_left_eq_sub]

theorem forms_determine (hp : p ∈ e.baseSet)
    (he : D.connectionForm e p = L.connectionForm e p)
    (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) : D Y p = L Y p := by
  apply ContinuousLinearMap.ext
  intro v
  rw [vector_formula D e hp hy v, vector_formula L e hp hy v, he]

end Frame

theorem difference (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) :
    D.difference L p (Y p) = D Y p - L Y p :=
  D.isCovariantDerivativeOnUniv.difference_apply L.isCovariantDerivativeOnUniv
    (mem_univ p) hy

theorem values_only (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (hz : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) p)
    (h : Y p = Z p) : D Y p - L Y p = D Z p - L Z p := by
  rw [← difference D L hy, ← difference D L hz, h]

theorem vanishing (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p)
    (h : Y p = 0) : D Y p = L Y p := by
  apply sub_eq_zero.mp
  rw [← difference D L hy, h, map_zero]

theorem recover (hy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Y) p) :
    L.addOneForm (D.difference L) Y p = D Y p := by
  change L Y p + D.difference L p (Y p) = _
  rw [difference D L hy, add_comm, sub_add_cancel]

end FrameConnections
