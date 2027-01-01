import TwoRadius.ManifoldFrame
import TwoRadius.MetricRay

open Bundle Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace TwoRadius.Orbit
open TwoRadius.Frame
open TwoRadius.Frame.Axis (r)

private theorem bracket_jet {a b c : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s) (row col slot : Axis) :
    HasDerivAt (fun z => (orbitRates a b c z).bracket row col slot)
      ((radialJet (orbitRates a b c) s).bracket row col slot) s := by
  have x := (logRate_diff sa pa.ne').hasDerivAt
  have y := (logRate_diff sb pb.ne').hasDerivAt
  have z := (logRate_diff sc pc.ne').hasDerivAt
  have ba {u v w : ℝ → ℝ} (u' : ContDiff ℝ ∞ u) (v' : ContDiff ℝ ∞ v) (w' : ContDiff ℝ ∞ w)
      (pv : 0<v s) (pw : 0<w s) : DifferentiableAt ℝ (fun t => 2*u t/(v t*w t)) s :=
    ((u'.differentiable (by simp) s).const_mul 2).div
      ((v'.differentiable (by simp) s).mul (w'.differentiable (by simp) s)) (mul_pos pv pw).ne'
  have p := (ba sa sb sc pb pc).hasDerivAt
  have q := (ba sb sc sa pc pa).hasDerivAt
  have t := (ba sc sa sb pa pb).hasDerivAt
  cases row <;> cases col <;> cases slot <;>
    first | exact x | exact x.neg | exact y | exact y.neg | exact z | exact z.neg |
      exact p | exact p.neg | exact q | exact q.neg | exact t | exact t.neg | exact hasDerivAt_const s 0

private theorem koszul_jet {a b c : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s) (row col slot : Axis) :
    HasDerivAt (fun z => koszul (orbitRates a b c z).bracket row col slot)
      (koszul (radialJet (orbitRates a b c) s).bracket row col slot) s := by
  have h := bracket_jet sa sb sc pa pb pc
  exact (((h row col slot).sub (h col slot row)).add (h slot row col)).div_const 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- Hessian in a frame on the manifold, computed from the differential and
the Levi-Civita connection. -/
def manifoldHess (X : Fields I (M := M)) (f : M → ℝ) (p : M) (row col : Axis) :=
  mvfderiv I (fun y => mvfderiv I f y (X col y)) p (X row p) -
    mvfderiv I f p (connection I X row col p)

/-- Both geometric soliton equations at a point in an orthonormal frame.
The Ricci tensor is the trace of the manifold curvature commutator. -/
structure ShrinkerAt (X : Fields I (M := M)) (f : M → ℝ) (p : M) : Prop where
  tensor : ∀ row col, manifoldRicci I X p row col+manifoldHess I X f p row col=inner ℝ (X row p) (X col p)/2
  normalization : contract (fun row => manifoldRicci I X p row row)+
    contract (fun row => (mvfderiv I f p (X row p))^2)=f p

/-- Geometric frame data on an open set of principal orbits. The bracket
condition is the diagonal SU(2) frame relation. It involves only the metric
lengths and their first derivatives. -/
structure PrincipalPatch (X : Fields I (M := M)) (U : Set M) (s : M → ℝ) (a b c : ℝ → ℝ) : Prop
    extends OrthonormalPatch I X U where
  s_regular : ∀ p∈U, MDiffAt s p
  normal : ∀ p∈U, ∀ row, mvfderiv I s p (X row p)=if row=r then 1 else 0
  brackets : ∀ p∈U, structureCoefficients I X p=(orbitRates a b c (s p)).bracket

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] in
theorem radial_chain_rule {s : M → ℝ} {f : ℝ → ℝ} {p : M} {D : ℝ} (ds : MDiffAt s p)
    (df : HasDerivAt f D (s p)) (v : TangentSpace I p) :
    mvfderiv I (f ∘ s) p v=D*mvfderiv I s p v := by
  rw [mvfderiv_comp_apply p df.differentiableAt.mdifferentiableAt ds,mvfderiv_eq_fderiv]
  change fderiv ℝ f (s p) (mvfderiv I s p v)=_
  rw [fderiv_eq_deriv_mul,df.deriv]

/-- Regularity of the connection coefficients follows from the smooth
positive lengths, the fixed brackets and the differentiable frame.
The frame expansion supplies the requisite derivative of each section. -/
theorem PrincipalPatch.connection_regular
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (P : PrincipalPatch I X U s a b c) {p : M} (hp : p∈U)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pa : 0<a (s p)) (pb : 0<b (s p)) (pc : 0<c (s p)) (row col : Axis) :
    MDiffAt (T% (connection I X row col)) p := by
  let Γ := fun l y => koszul (orbitRates a b c (s y)).bracket row col l
  have reg (l : Axis) : MDiffAt (Γ l) p :=
    (koszul_jet sa sb sc pa pb pc row col l).differentiableAt.mdifferentiableAt.comp p (P.s_regular p hp)
  let Y := fun l (q : M) => Γ l q • X l q
  have smooth : MDiffAt (T% (fun q => ∑ l, Y l q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := Y)
      (fun l _ => (reg l).fun_smul_section (P.regular p hp l))
  apply smooth.congr_of_eventuallyEq
  filter_upwards [P.isOpen.mem_nhds hp] with q hq
  suffices h : connection I X row col q=∑ l, Y l q by rw [h]
  obtain ⟨B,hB⟩ := P.basis q hq
  conv_lhs => rw [← B.sum_repr' (connection I X row col q)]
  apply Finset.sum_congr rfl
  intro l _
  have coeff : inner ℝ (X l q) (connection I X row col q)=Γ l q := (real_inner_comm ..).trans
    ((connection_in_frame I P.toOrthonormalPatch hq row col l).trans
      (congrArg (fun C => koszul C row col l) (P.brackets q hq)))
  simp only [hB,coeff,Y]

/-- All components of the actual manifold curvature in the principal
frame, before imposing any soliton equation. -/
theorem PrincipalPatch.native_curvature
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (P : PrincipalPatch I X U s a b c) {p : M} (hp : p∈U)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pa : 0<a (s p)) (pb : 0<b (s p)) (pc : 0<c (s p)) (row col d l : Axis) :
    inner ℝ (curvatureVector I X row col d p) (X l p)=
      curvature (orbitRates a b c (s p)).bracket (radialJet (orbitRates a b c) (s p)).bracket row col d l :=
  curvature_in_frame I P.toOrthonormalPatch hp (P.brackets p hp)
    (dv := radialJet (orbitRates a b c) (s p)) (P.connection_regular I hp sa sb sc pa pb pc) (fun row col d l => by
      let phi := fun z => koszul (orbitRates a b c z).bracket col d l
      have he : (fun y => koszul (structureCoefficients I X y) col d l) =ᶠ[𝓝 p] phi ∘ s :=
        Filter.eventuallyEq_of_mem (P.isOpen.mem_nhds hp) fun y hy => congrArg (fun C => koszul C col d l) (P.brackets y hy)
      rw [mvf_eq I he,radial_chain_rule I (P.s_regular p hp) (koszul_jet sa sb sc pa pb pc col d l),P.normal p hp]
      split <;> simp_all only [mul_one,mul_zero]) row col d l

/-- Convert the geometric shrinker equations on an actual principal patch
to the orthonormal-frame equations. The potential and frame coefficients
need only agree with their radial expressions on the patch. -/
theorem PrincipalPatch.soliton_on_ray
    {X : Fields I (M := M)} {U : Set M} {s fM : M → ℝ} {a b c f : ℝ → ℝ}
    (P : PrincipalPatch I X U s a b c) {p : M} (hp : p∈U)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a (s p)) (pb : 0<b (s p)) (pc : 0<c (s p))
    (pot : EqOn fM (f ∘ s) U) (sol : ShrinkerAt I X fM p) : SolitonOnRay a b c f (s p) := by
  let v := orbitRates a b c (s p)
  let dv := radialJet (orbitRates a b c) (s p)
  have curv (row col d l : Axis) := P.native_curvature I hp sa sb sc pa pb pc row col d l
  have ric (row col : Axis) : manifoldRicci I X p row col=Frame.ricci v dv row col :=
    congrArg contract (funext fun m => curv m row col m)
  have grad (y : M) (hy : y∈U) (row : Axis) :
      mvfderiv I fM y (X row y)=if row=r then deriv f (s y) else 0 := by
    have he := Filter.eventuallyEq_of_mem (P.isOpen.mem_nhds hy) (fun y hy => pot hy)
    rw [mvf_eq I he,radial_chain_rule I (P.s_regular y hy) ((sf.differentiable (by simp) _).hasDerivAt),P.normal y hy]
    split <;> simp
  obtain ⟨B,hB⟩ := P.basis p hp
  have hess (row col : Axis) : manifoldHess I X fM p row col=Frame.hess v (deriv f (s p)) (deriv (deriv f) (s p)) row col := by
    have term : mvfderiv I fM p (connection I X row col p)=koszul v.bracket row col r*deriv f (s p) := by
      nth_rw 1 [← B.sum_repr' (connection I X row col p)]
      rw [map_sum]
      simp_rw [map_smul,smul_eq_mul,hB,grad p hp]
      have pick (m : Axis) : inner ℝ (X m p) (connection I X row col p)=koszul v.bracket row col m :=
        (real_inner_comm ..).trans ((connection_in_frame I P.toOrthonormalPatch hp row col m).trans
          (congrArg (fun C => koszul C row col m) (P.brackets p hp)))
      simp [pick]
    unfold manifoldHess Frame.hess
    rw [term]
    congr 1
    by_cases hj : col=r
    · have he : (fun y => mvfderiv I fM y (X col y)) =ᶠ[𝓝 p] deriv f ∘ s :=
        Filter.eventuallyEq_of_mem (P.isOpen.mem_nhds hp) (fun y hy => by simpa [hj] using grad y hy col)
      rw [mvf_eq I he,radial_chain_rule I (P.s_regular p hp) (((contDiff_infty_iff_deriv.mp sf).2.differentiable (by simp) _).hasDerivAt),P.normal p hp]
      by_cases hi : row=r <;> simp [hi,hj]
    · have he : (fun y => mvfderiv I fM y (X col y)) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
        Filter.eventuallyEq_of_mem (P.isOpen.mem_nhds hp) (fun y hy => by simpa [hj] using grad y hy col)
      rw [mvf_eq I he,mvfderiv_const]; simp [hj]
  constructor
  · intro row col
    have eq := sol.tensor row col
    rw [ric,hess,← hB,← hB,B.inner_eq_ite] at eq
    split at eq <;> simp_all [v,dv]
  · have eq := sol.normalization
    simp_rw [ric,grad p hp] at eq
    simpa [contract,pot hp] using eq

end TwoRadius.Orbit
