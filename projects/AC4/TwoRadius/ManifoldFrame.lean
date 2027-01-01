import TwoRadius.OrbitFrame
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The curvature contraction in OrbitFrame computed with Mathlib's
Levi-Civita connection on the tangent bundle of a Riemannian manifold. -/

noncomputable section
open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace TwoRadius.Frame
open Axis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

abbrev Fields := Axis → (p : M) → TangentSpace I p

def connection (X : Fields I (M := M)) (a b : Axis) (p : M) : TangentSpace I p :=
  CovariantDerivative.leviCivitaConnection I M (X b) p (X a p)

def structureCoefficients (X : Fields I (M := M)) (p : M) : Coeff := fun a b d =>
  inner ℝ (X d p) (mlieBracket I (X a) (X b) p)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] in
theorem mvf_eq {u v : M → ℝ} {p : M} (eq : u =ᶠ[𝓝 p] v) :
    mvfderiv I u p=mvfderiv I v p := by
  unfold mvfderiv; rw [eq.eq_of_nhds,eq.mfderiv_eq]; rfl

/-- The four vector fields give an orthonormal basis throughout an open
principal patch. This includes the dimension and spanning condition. -/
structure OrthonormalPatch (X : Fields I (M := M)) (U : Set M) : Prop where
  isOpen : IsOpen U
  regular : ∀ p∈U, ∀ a, MDiffAt (T% (X a)) p
  basis : ∀ p∈U, ∃ B : OrthonormalBasis Axis ℝ (TangentSpace I p), ∀ a, B a=X a p

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] in
private theorem gram {X : Fields I (M := M)} {U : Set M} (h : OrthonormalPatch I X U)
    {p : M} (hp : p∈U) (a b : Axis) :
    (fun y => inner ℝ (X a y) (X b y)) =ᶠ[𝓝 p] fun _ => if a=b then (1:ℝ) else 0 := by
  filter_upwards [h.isOpen.mem_nhds hp] with y hy
  obtain ⟨B,hh⟩ := h.basis y hy
  rw [← hh,← hh,B.inner_eq_ite]

theorem connection_in_frame {X : Fields I (M := M)} {U : Set M} (h : OrthonormalPatch I X U)
    {p : M} (hp : p∈U) (a b l : Axis) :
    inner ℝ (connection I X a b p) (X l p)=koszul (structureCoefficients I X p) a b l := by
  have dg (u v : Axis) : mvfderiv I (fun y => inner ℝ (X u y) (X v y)) p=0 := by
    rw [mvf_eq I (gram I h hp u v),mvfderiv_const]
  unfold connection
  rw [CovariantDerivative.leviCivitaConnection_apply_inner I (h.regular p hp a) (h.regular p hp b)
    (h.regular p hp l),dg,dg,dg]
  unfold koszul structureCoefficients
  dsimp only
  rw [mlieBracket_swap_apply (V := X b) (W := X a),mlieBracket_swap_apply (V := X l) (W := X b),
    mlieBracket_swap_apply (V := X a) (W := X l)]
  simp [inner_neg_right]; ring

private theorem sum_axes (u : Axis → ℝ) : ∑ a, u a=contract u := by
  have eq : (Finset.univ : Finset Axis)={r,i,j,k} := by ext a; cases a <;> decide
  rw [eq]; simp [contract]; ring

/-- Curvature of the Levi-Civita connection evaluated on the three frame
fields. This is the commutator definition, with the Lie bracket correction. -/
def curvatureVector (X : Fields I (M := M)) (a b d : Axis) (p : M) : TangentSpace I p :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  cov (connection I X b d) p (X a p) - cov (connection I X a d) p (X b p) -
    cov (X d) p (mlieBracket I (X a) (X b) p)

def manifoldRicci (X : Fields I (M := M)) (p : M) (a b : Axis) : ℝ :=
  contract fun m => inner ℝ (curvatureVector I X m a b p) (X m p)

/-- Koszul curvature in an orthonormal frame with arbitrary angular and
radial first derivatives of its connection coefficients. -/
def frameCurvature (C : Coeff) (T : Axis → Coeff) (a b d l : Axis) :=
  T a b d l - T b a d l +
    contract (fun m => koszul C b d m*koszul C a m l-koszul C a d m*koszul C b m l-C a b m*koszul C m d l)

theorem curvature_in_general_frame {X : Fields I (M := M)} {U : Set M} (h : OrthonormalPatch I X U)
    {p : M} (hp : p∈U) {C : Coeff} {T : Axis → Coeff}
    (value : structureCoefficients I X p=C)
    (reg : ∀ a b, MDiffAt (T% (connection I X a b)) p)
    (jet : ∀ a b d l, mvfderiv I (fun y => koszul (structureCoefficients I X y) b d l) p (X a p)=T a b d l)
    (a b d l : Axis) : inner ℝ (curvatureVector I X a b d p) (X l p)=frameCurvature C T a b d l := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  obtain ⟨B,hB⟩ := h.basis p hp
  have cp (u v' z : Axis) := (connection_in_frame I h hp u v' z).trans (congrArg (fun c => koszul c u v' z) value)
  have skew (a' m : Axis) : koszul C a' l m= -koszul C a' m l := by
    have anti (u v z : Axis) : C u v z= -C v u z := by
      rw [← value]; unfold structureCoefficients
      rw [mlieBracket_swap_apply (V := X u) (W := X v),inner_neg_right]
    unfold koszul
    linear_combination (anti a' l m + anti m a' l - anti l m a')/2
  have outer (a' b' : Axis) :
      inner ℝ (cov (connection I X b' d) p (X a' p)) (X l p)=
      T a' b' d l+
        contract (fun m => koszul C b' d m*koszul C a' m l) := by
    have prod := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
      (X a') (reg b' d) (h.regular p hp l)
    have eq : (fun y => inner ℝ (connection I X b' d y) (X l y)) =ᶠ[𝓝 p]
        fun y => koszul (structureCoefficients I X y) b' d l :=
      Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun _ hy => connection_in_frame I h hy b' d l
    rw [mvf_eq I eq,jet] at prod
    change _=inner ℝ (cov (connection I X b' d) p (X a' p)) (X l p)+
      inner ℝ (connection I X b' d p) (connection I X a' l p) at prod
    rw [← B.sum_inner_mul_inner (connection I X b' d p) (connection I X a' l p)] at prod
    have second (m : Axis) : inner ℝ (X m p) (connection I X a' l p) = -koszul C a' m l :=
      (real_inner_comm ..).trans ((cp a' l m).trans (skew a' m))
    simp_rw [hB,second,cp] at prod
    rw [sum_axes] at prod
    unfold contract at prod ⊢; linarith only [prod]
  have bracketTerm : inner ℝ (cov (X d) p (mlieBracket I (X a) (X b) p)) (X l p)=
      contract (fun m => C a b m*koszul C m d l) := by
    nth_rw 1 [← B.sum_repr' (mlieBracket I (X a) (X b) p)]
    rw [map_sum,sum_inner]
    simp_rw [map_smul,real_inner_smul_left,hB]
    have C (m : Axis) : inner ℝ (X m p) (mlieBracket I (X a) (X b) p)=C a b m :=
      congrFun (congrFun (congrFun value a) b) m
    simp_rw [C]; rw [sum_axes]; exact congrArg contract (funext fun m => congrArg (_ * ·) (cp m d l))
  change inner ℝ (_-_-_) _=_
  rw [inner_sub_left,inner_sub_left,outer,outer,bracketTerm]
  unfold frameCurvature contract; ring

/-- The sole first-jet input concerns derivatives of the Koszul coefficients
of the given frame. The covariant derivatives and curvature are computed. -/
theorem curvature_in_frame {X : Fields I (M := M)} {U : Set M} (h : OrthonormalPatch I X U)
    {p : M} (hp : p∈U) {v dv : Rates}
    (value : structureCoefficients I X p=v.bracket)
    (reg : ∀ a b, MDiffAt (T% (connection I X a b)) p)
    (jet : ∀ a b d l, mvfderiv I (fun y => koszul (structureCoefficients I X y) b d l) p (X a p)=
      if a=r then koszul dv.bracket b d l else 0) (a b d l : Axis) :
    inner ℝ (curvatureVector I X a b d p) (X l p)=curvature v.bracket dv.bracket a b d l := curvature_in_general_frame I h hp value reg jet a b d l

end TwoRadius.Frame
