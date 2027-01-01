import IndexTheory.Index.ReducibleEquationRecenter
import IndexTheory.Index.LocalGraphExcision
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ExcisionPhysicalNonzero
open Set Metric Topology
open ReducibleEquationRecenter
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A zero physical spinor in the genuine recentered zero set is the origin.
Only the actual left inverse is used; no regularity or compactness is assumed. -/
theorem zero_spinor_eq_zero
    (G : P × E → F) (f1 : P × E → Z)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (p : P) (η : Z) (hη : -(c+L p)=η)
    (x : P × E) (hx : equation G f1 p u η x=0) (hspin : x.2=0) : x=0 := by
  have hphys : u+(recenter p u x).2=0 := by
    change u+(x.2-u)=0
    rw [hspin,zero_sub,add_neg_cancel]
  have hcurv := congrArg Prod.snd hx
  change f1 (recenter p u x)-η=0 at hcurv
  rw [hf1] at hcurv
  change B (u+(recenter p u x).2) (u+(recenter p u x).2)-
    (c+L (p+x.1))-η=0 at hcurv
  rw [hphys,map_zero,zero_sub,← hη] at hcurv
  have hs : L (p+x.1)=L p := add_left_cancel (neg_injective (sub_eq_zero.mp hcurv))
  have hinj : Function.Injective L := by
    intro a b hab
    have ha := DFunLike.congr_fun hl a
    have hb := DFunLike.congr_fun hl b
    exact ha.symm.trans ((congrArg T3 hab).trans hb)
  have hp : x.1=0 := add_left_cancel ((hinj hs).trans (add_zero p).symm)
  exact Prod.ext hp hspin

/-- Deleting the actual graph ball removes every physical-zero point, including
all possible reducibles; no assumed positive spinor cutoff is substituted. -/
theorem exterior_spinor_ne_zero {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (G : P × E → F) (f1 : P × E → Z)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (p : P) (η : Z) (hη : -(c+L p)=η)
    (π : P × E →L[ℝ] K) (δ r : ℝ) (hδ : 0<δ) (hr : 0<r)
    (x : {x : P × E // equation G f1 p u η x=0})
    (hx : x ∈ LocalGraphExcision.exterior (equation G f1 p u η) π δ r) : x.val.2≠0 := by
  intro hspin
  have hz := zero_spinor_eq_zero G f1 L T3 hl B c u hf1 p η hη x.val x.property hspin
  apply hx
  change x.val ∈ ball 0 δ ∧ ‖π x.val‖<r
  rw [hz,map_zero,norm_zero]
  exact ⟨mem_ball_self hδ,hr⟩

/-- Compactness and genuine nonvanishing produce a uniform positive norm bound,
including an empty retained set. This is derived after excision, not assumed. -/
theorem compact_nonzero_uniform_lower_bound {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] (S : Set X) (hc : IsCompact S) (f : X → V)
    (hf : ContinuousOn f S) (hn : ∀ x ∈ S, f x≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x ∈ S, ε≤‖f x‖ := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hs hf.norm
    exact ⟨‖f x‖,norm_pos_iff.mpr (hn x hx),fun y hy => hmin hy⟩
  · exact ⟨1,by norm_num,fun x hx => False.elim (hs ⟨x,hx⟩)⟩
/-- Weight-one Circle is free at every retained point, by the actual nonzero
physical spinor. This uses the original action on the unchanged product norm. -/
theorem fixedFirst_free [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (x : P × E) (hx : x.2≠0) (z : Circle)
    (hz : OriginalProductCircleAction.fixedFirst P E z x=x) : z=1 := by
  apply Circle.ext
  have hs : (z : ℂ) • x.2=(1 : ℂ) • x.2 := by
    rw [one_smul]
    exact congrArg Prod.snd hz
  exact smul_left_injective ℂ hx hs

/-- A genuine injective continuous realization, for example the original H4→L2
map, also has a derived uniform positive norm on the compact retained region. -/
theorem compact_injective_uniform_lower_bound {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set X) (hc : IsCompact S) (f : X → E) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, f x≠0) (i : E →L[ℝ] V) (hi : Function.Injective i) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x ∈ S, ε≤‖i (f x)‖ := by
  apply compact_nonzero_uniform_lower_bound S hc (fun x => i (f x))
    (i.continuous.comp_continuousOn hf)
  intro x hx hz
  exact hn x hx (hi (hz.trans i.map_zero.symm))
end IndexTheory.Index.ExcisionPhysicalNonzero
#lint- only unusedArguments simpNF synTaut
