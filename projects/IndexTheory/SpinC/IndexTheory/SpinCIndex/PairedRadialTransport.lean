import IndexTheory.SpinCIndex.MovingDirectionSource
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Algebra.BigOperators.Pi

/-! Pairing the SAME two recursions and Hessians does not require a new
heat coefficient or source. The actual radial integrals are integrable from
continuity on the retained star-shaped domain. -/

noncomputable section
open Set DifferentialGeometry.Integral
open scoped Topology
namespace IndexTheory.SpinCIndex
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous sources may be paired inside the actual radial integral. -/
theorem radialIntegral_prod [CompleteSpace F] [CompleteSpace G]
    (k : ℕ) {f : E → F} {g : E → G} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {x : E} (hx : x ∈ U) :
    radialIntegral k (fun y => (f y, g y)) x = (radialIntegral k f x, radialIntegral k g x) := by
  apply Prod.ext
  · exact map_radialIntegral (ContinuousLinearMap.fst ℝ F G) k hstar (hf.prodMk hg) hx
  · exact map_radialIntegral (ContinuousLinearMap.snd ℝ F G) k hstar (hf.prodMk hg) hx

/-- The actual second derivative of a C2 pair is the pair of its original Hessians. -/
theorem fderiv_fderiv_prod {f : E → F} {g : E → G} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => (f y, g y))) x X Y =
      (fderiv ℝ (fderiv ℝ f) x X Y, fderiv ℝ (fderiv ℝ g) x X Y) := by
  apply Prod.ext
  · exact (fderiv_fderiv_clm_comp (ContinuousLinearMap.fst ℝ F G) (hf.prodMk hg) X Y).symm
  · exact (fderiv_fderiv_clm_comp (ContinuousLinearMap.snd ℝ F G) (hf.prodMk hg) X Y).symm

/-- Pair two original normalized first recursions on the SAME retained domain.
No additivity of non-integrable, totalized Bochner integrals is assumed. -/
theorem paired_first_radial_transport [CompleteSpace F] [CompleteSpace G]
    (ρ : E → ℝ) (Sp Up : E → F) (Sm Um : E → G) {U : Set E}
    (hstar : StarConvex ℝ 0 U)
    (hsp : ContinuousOn (fun y => (ρ y)⁻¹ • Sp y) U)
    (hsm : ContinuousOn (fun y => (ρ y)⁻¹ • Sm y) U)
    (hup : ∀ y ∈ U, Up y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • Sp z) y)
    (hum : ∀ y ∈ U, Um y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • Sm z) y)
    {x : E} (hx : x ∈ U) :
    (Up x, Um x) = ρ x • radialIntegral 0 (fun y => (ρ y)⁻¹ • (Sp y, Sm y)) x := by
  rw [hup x hx, hum x hx]
  change _ = ρ x • radialIntegral 0 (fun y => ((ρ y)⁻¹ • Sp y, (ρ y)⁻¹ • Sm y)) x
  rw [radialIntegral_prod 0 hstar hsp hsm hx]
  rfl

section Algebra
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The SAME two normalized first recursions and center recursions give the
paired graded second coefficient. Pairing preserves the original Hessians;
no replacement source, recursion or potential is introduced. -/
theorem trace_second_transport_of_paired_moving_sources
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : (A × B) →L[ℝ] ℝ) (a : E → E →L[ℝ] (A × B)) (b : ι → E → E)
    (e : ι → E) (Ω : ι → ι → A × B) (ρ : E → ℝ) (Vp : A) (Vm : B)
    (Sp Up : E → A) (Sm Um : E → B) (U2p : A) (U2m : B)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (ha : ContDiffOn ℝ 2 a U) (hb : ∀ i, ContDiffOn ℝ 2 (b i) U)
    (ha0 : a 0 = 0) (hb0 : ∀ i, b i 0 = e i)
    (hjet : ∀ k i, fderiv ℝ a 0 (e k) (e i) = (1 / 2 : ℝ) • Ω k i)
    (hρ : ContDiffAt ℝ 2 ρ 0) (hρnz : ∀ y ∈ U, ρ y ≠ 0) (hρ0 : ρ 0 = 1)
    (hτV : τ (Vp, Vm) = 0)
    (hUp : ContDiffAt ℝ 2 Up 0) (hUm : ContDiffAt ℝ 2 Um 0)
    (hSp : ContinuousOn (fun y => (ρ y)⁻¹ • Sp y) U)
    (hSm : ContinuousOn (fun y => (ρ y)⁻¹ • Sm y) U)
    (hsourceTrace : ∀ y ∈ U, τ (Sp y, Sm y) =
      ρ y * ∑ i, τ (a y (b i y) * a y (b i y)))
    (hsource0p : Sp 0 = (∑ i, fderiv ℝ (fderiv ℝ (fun y => ρ y • (1 : A))) 0 (e i) (e i)) +
      Vp * (ρ 0 • 1))
    (hsource0m : Sm 0 = (∑ i, fderiv ℝ (fderiv ℝ (fun y => ρ y • (1 : B))) 0 (e i) (e i)) +
      Vm * (ρ 0 • 1))
    (hrecp : ∀ y ∈ U, Up y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • Sp z) y)
    (hrecm : ∀ y ∈ U, Um y = ρ y • radialIntegral 0 (fun z => (ρ z)⁻¹ • Sm z) y)
    (htwop : U2p = (1 / 2 : ℝ) •
      ((∑ i, fderiv ℝ (fderiv ℝ Up) 0 (e i) (e i)) + Vp * Up 0))
    (htwom : U2m = (1 / 2 : ℝ) •
      ((∑ i, fderiv ℝ (fderiv ℝ Um) 0 (e i) (e i)) + Vm * Um 0)) :
    τ (U2p, U2m) = (1 / 2 : ℝ) * τ (Vp * Vp, Vm * Vm) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  let L0 := fun W : E → A × B => ∑ i, fderiv ℝ (fderiv ℝ W) 0 (e i) (e i)
  apply trace_second_transport_of_moving_direction_source τ a b e Ω ρ (Vp, Vm)
    (fun y => (Sp y, Sm y)) (fun y => (Up y, Um y)) (U2p, U2m) L0
    hU hstar h0 ha hb ha0 hb0 hjet hρ hρnz hρ0 hτV (hUp.prodMk hUm)
    (hSp.prodMk hSm) hsourceTrace _ (fun _ _ => rfl) _ _
  · change (Sp 0, Sm 0) =
      (∑ i, fderiv ℝ (fderiv ℝ (fun y => ρ y • (1 : A × B))) 0 (e i) (e i)) + _
    simp_rw [fderiv_fderiv_smul_const _ hρ] at hsource0p hsource0m ⊢
    rw [← Finset.sum_smul] at hsource0p hsource0m ⊢
    exact Prod.ext hsource0p hsource0m
  · intro y hy
    exact paired_first_radial_transport ρ Sp Up Sm Um hstar hSp hSm hrecp hrecm hy
  · change (U2p, U2m) = (1 / 2 : ℝ) •
      ((∑ i, fderiv ℝ (fderiv ℝ (fun y => (Up y, Um y))) 0 (e i) (e i)) + _)
    simp_rw [fderiv_fderiv_prod hUp hUm]
    rw [← prod_mk_sum]
    exact Prod.ext htwop htwom

end Algebra
end IndexTheory.SpinCIndex
