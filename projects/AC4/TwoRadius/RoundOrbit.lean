import TwoRadius.PrincipalOrbit

/-! Weyl-flatness on a round SU(2) principal patch in dimension four. -/
open Set Filter Topology Bundle
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace TwoRadius.Frame
open Axis

def delta (a b : Axis) : ℝ := if a=b then 1 else 0

/-- Kulkarni–Nomizu product of the frame metric with the four-dimensional
Schouten tensor. The curvature slots use R(e_a,e_b)e_d paired with e_l. -/
def schoutenPart (R : Axis → Axis → ℝ) (a b d l : Axis) :=
  let scal := contract fun m => R m m
  let P := fun row col => (R row col-scal/6*delta row col)/2
  delta a l*P b d+delta b d*P a l-delta a d*P b l-delta b l*P a d

set_option maxHeartbeats 1800000 in
private theorem round_curvature (x y p : ℝ) (a b d l : Axis) :
    let v : Rates := ⟨x,x,x,p,p,p⟩
    let dv : Rates := ⟨y,y,y,-x*p,-x*p,-x*p⟩
    curvature v.bracket dv.bracket a b d l=schoutenPart (ricci v dv) a b d l := by
  dsimp only
  let v : Rates := ⟨x,x,x,p,p,p⟩
  let dv : Rates := ⟨y,y,y,-x*p,-x*p,-x*p⟩
  let rr := -(3*y+3*x^2)
  let tt := p^2/2-y-3*x^2
  have diag (a b : Axis) : ricci v dv a b=if a=b then (if a=r then rr else tt) else 0 := by
    by_cases h : a=b
    · subst b
      cases a <;> simp [v,dv,rr,tt,radial_ricci,first_ricci,second_ricci,third_ricci,intrinsic] <;> ring
    · simp [h,mixed_ricci v dv h]
  change curvature v.bracket dv.bracket a b d l=schoutenPart (ricci v dv) a b d l
  simp only [schoutenPart,diag,contract]
  cases a <;> cases b <;> cases d <;> cases l <;>
    simp [delta,curvature,contract,koszul,Rates.bracket,v,dv,rr,tt] <;> ring

end TwoRadius.Frame
namespace TwoRadius.Orbit
open TwoRadius.Frame

theorem round_frame_weyl {a : ℝ → ℝ} {t : ℝ} (sa : ContDiff ℝ ∞ a) (pa : 0<a t) (row col slot l : Axis) :
    let v := orbitRates a a a t
    let dv := radialJet (orbitRates a a a) t
    curvature v.bracket dv.bracket row col slot l=schoutenPart (ricci v dv) row col slot l := by
  have eq : (fun s => 2*a s/(a s*a s)) =ᶠ[𝓝 t] fun s => 2/a s := by
    filter_upwards [sa.continuous.continuousAt.eventually (lt_mem_nhds pa)] with s hs
    field_simp [hs.ne']
  have d := ((hasDerivAt_const t (2:ℝ)).div (sa.differentiable (by simp) t).hasDerivAt pa.ne').deriv
  have h : deriv (fun s => 2*a s/(a s*a s)) t= -logRate a t*(2*a t/(a t*a t)) := by
    change deriv (fun s => 2/a s) t=_ at d
    rw [eq.deriv_eq,d]; dsimp [logRate]; field_simp [pa.ne']; ring
  dsimp only [orbitRates,radialJet]
  rw [h]
  exact Frame.round_curvature ..

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- On a three-radius chart, equality of the three radius germs at the
arclength of a point suffices for the native Weyl tensor to vanish there. -/
theorem PrincipalPatch.weyl_of_equal_germs
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (P : PrincipalPatch I X U s a b c) {p : M} (hp : p∈U)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pos : 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (ab : b =ᶠ[𝓝 (s p)] a) (ac : c =ᶠ[𝓝 (s p)] a) (row col slot l : Axis) :
    inner ℝ (curvatureVector I X row col slot p) (X l p)=schoutenPart (manifoldRicci I X p) row col slot l := by
  have h := P.native_curvature I hp sa sb sc pos.1 pos.2.1 pos.2.2
  have germ := orbitRates_congr (a := a) Filter.EventuallyEq.rfl ab ac
  have curv := fun row col slot m => (h row col slot m).trans (by rw [germ.eq_of_nhds,radialJet_congr germ])
  have ric : manifoldRicci I X p=Frame.ricci (orbitRates a a a (s p)) (radialJet (orbitRates a a a) (s p)) :=
    funext fun row => funext fun col => congrArg contract (funext fun m => curv m row col m)
  rw [curv,ric]
  exact round_frame_weyl sa pos.1 row col slot l

/-- For the Euclidean radius germs the entire curvature tensor vanishes. -/
theorem PrincipalPatch.flat_of_euclidean_germs
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (P : PrincipalPatch I X U s a b c) {p : M} (hp : p∈U)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (pos : 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p)) (ht : 0<s p)
    (ha : a =ᶠ[𝓝 (s p)] id) (hb : b =ᶠ[𝓝 (s p)] id) (hc : c =ᶠ[𝓝 (s p)] id)
    (row col slot l : Axis) : inner ℝ (curvatureVector I X row col slot p) (X l p)=0 := by
  let t := s p
  have eq := orbitRates_congr ha hb hc
  have native := P.native_curvature I hp sa sb sc pos.1 pos.2.1 pos.2.2 row col slot l
  rw [native,eq.eq_of_nhds,radialJet_congr eq,round_frame_weyl contDiff_id ht]
  have dl : deriv (logRate (id : ℝ → ℝ)) t= -(1/t^2) := by
    have h : logRate (id : ℝ → ℝ)=fun z => 1/z := by funext z; simp [logRate]
    rw [h]
    exact (show HasDerivAt (fun z : ℝ => 1/z) (-(1/t^2)) t by
      convert (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne' using 1 <;> first | rfl | (simp; ring)).deriv
  have ric : Frame.ricci (orbitRates id id id t) (radialJet (orbitRates id id id) t)=fun _ _ => 0 := by
    funext u v
    by_cases same : u=v
    · subst v
      cases u <;>
        simp only [radial_ricci,first_ricci,second_ricci,third_ricci,orbitRates,radialJet,intrinsic,dl] <;>
        simp [logRate] <;> field_simp [ht.ne'] <;> ring
    · exact mixed_ricci _ _ same
  change schoutenPart (Frame.ricci (orbitRates id id id t) (radialJet (orbitRates id id id) t)) row col slot l=0
  rw [ric]; simp [schoutenPart,contract]

/-- The full Levi-Civita curvature equals its Schouten part on a round
principal patch, independently of the shrinker potential. -/
theorem PrincipalPatch.round_weyl_zero
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a : ℝ → ℝ}
    (P : PrincipalPatch I X U s a a a) {p : M} (hp : p∈U) (sa : ContDiff ℝ ∞ a)
    (pa : 0<a (s p)) (row col slot l : Axis) :
    inner ℝ (curvatureVector I X row col slot p) (X l p)=schoutenPart (manifoldRicci I X p) row col slot l :=
  P.weyl_of_equal_germs I hp sa sa sa ⟨pa,pa,pa⟩ .rfl .rfl row col slot l

end TwoRadius.Orbit
