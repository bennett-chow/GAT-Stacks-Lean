import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Koszul and curvature contractions in a diagonal SU(2) orthonormal frame.
The radial normal is `r`; the three orbit vectors are obtained by dividing
the bracket-normalized invariant fields by their lengths. -/
namespace TwoRadius.Frame
noncomputable section

inductive Axis | r | i | j | k
  deriving DecidableEq
open Axis

instance : Fintype Axis := ⟨{r,i,j,k},by intro a; cases a <;> decide⟩

abbrev Coeff := Axis → Axis → Axis → ℝ

/-- The six independent structure coefficients of the radial orthonormal
frame: logarithmic derivatives of the lengths, and the three cyclic brackets. -/
structure Rates where
  x : ℝ
  y : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  t : ℝ

def Rates.bracket (v : Rates) : Coeff
  | r,i,i => -v.x | i,r,i => v.x
  | r,j,j => -v.y | j,r,j => v.y
  | r,k,k => -v.z | k,r,k => v.z
  | j,k,i => v.p | k,j,i => -v.p
  | k,i,j => v.q | i,k,j => -v.q
  | i,j,k => v.t | j,i,k => -v.t
  | _,_,_ => 0

def contract (f : Axis → ℝ) := f r+f i+f j+f k

/-- Koszul in an orthonormal frame: the output slot is last. -/
def koszul (c : Coeff) (a b d : Axis) := (c a b d-c b d a+c d a b)/2

/-- R(e_a,e_b)e_d paired with e_l. Each frame coefficient is constant along
principal orbits. The second array contains the radial derivatives of the
brackets; Koszul is linear in these coefficients. -/
def curvature (c dc : Coeff) (a b d l : Axis) :=
  (if a=r then koszul dc b d l else 0) - (if b=r then koszul dc a d l else 0) +
  contract (fun m => koszul c b d m*koszul c a m l-koszul c a d m*koszul c b m l-
    c a b m*koszul c m d l)

def ricci (v dv : Rates) (a b : Axis) := contract fun m => curvature v.bracket dv.bracket m a b m

def intrinsic (p q t : ℝ) := (p^2-(q-t)^2)/2

macro "frame_calc" : tactic => `(tactic|
  (simp [ricci,contract,curvature,koszul,Rates.bracket,intrinsic]; ring))

theorem radial_ricci (v dv : Rates) :
    ricci v dv r r= -(dv.x+dv.y+dv.z)-(v.x^2+v.y^2+v.z^2) := by frame_calc

theorem first_ricci (v dv : Rates) :
    ricci v dv i i=intrinsic v.p v.q v.t-dv.x-(v.x+v.y+v.z)*v.x := by frame_calc

theorem second_ricci (v dv : Rates) :
    ricci v dv j j=intrinsic v.q v.t v.p-dv.y-(v.x+v.y+v.z)*v.y := by frame_calc

theorem third_ricci (v dv : Rates) :
    ricci v dv k k=intrinsic v.t v.p v.q-dv.z-(v.x+v.y+v.z)*v.z := by frame_calc

theorem mixed_ricci (v dv : Rates) {a b : Axis} (hne : a≠b) : ricci v dv a b=0 := by
  cases a <;> cases b <;> first | contradiction | simp [ricci,contract,curvature,koszul,Rates.bracket]

/-- Hessian of an invariant potential with outward first and second derivatives F and dF. -/
def hess (v : Rates) (F dF : ℝ) (a b : Axis) :=
  (if a=r ∧ b=r then dF else 0)-koszul v.bracket a b r*F

theorem hess_diag (v : Rates) (F dF : ℝ) : hess v F dF r r=dF ∧
    hess v F dF i i=F*v.x ∧ hess v F dF j j=F*v.y ∧ hess v F dF k k=F*v.z := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [hess,koszul,Rates.bracket] <;> ring

/-- The diagonal-frame specialization of the normalized geometric soliton
equations Ric+Hess f=g/2 and scal+|grad f|²=f. -/
structure NormalizedSoliton (v dv : Rates) (f F dF : ℝ) : Prop where
  tensor : ∀ a b, ricci v dv a b+hess v F dF a b=if a=b then 1/2 else 0
  scalar : contract (fun a => ricci v dv a a)+F^2=f

/-- The trace follows from the original tensor and scalar normalizations. -/
theorem NormalizedSoliton.trace {v dv : Rates} {f F dF : ℝ} (h : NormalizedSoliton v dv f F dF) :
    dF=(F-v.x-v.y-v.z)*F-(f-2) := by
  obtain ⟨r₀,i₀,j₀,k₀⟩ := hess_diag v F dF
  have hr := h.tensor r r; have hi := h.tensor i i
  have hj := h.tensor j j; have hk := h.tensor k k
  rw [r₀,ite_eq_left rfl] at hr; rw [i₀,ite_eq_left rfl] at hi
  rw [j₀,ite_eq_left rfl] at hj; rw [k₀,ite_eq_left rfl] at hk
  have sc := h.scalar; unfold contract at sc; linarith only [hr,hi,hj,hk,sc]

/-- Eliminating the radial expansion from a pair of tangential soliton
equations yields the factored force in the ratio-flux equation. -/
theorem ricci_difference {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    intrinsic (2*a/(b*c)) (2*b/(c*a)) (2*c/(a*b)) -
      intrinsic (2*b/(c*a)) (2*c/(a*b)) (2*a/(b*c)) =
        4*(a^2-b^2)*(a^2+b^2-c^2)/(a*b*c)^2 := by
  unfold intrinsic; field_simp [ha.ne',hb.ne',hc.ne']; ring

end
end TwoRadius.Frame
