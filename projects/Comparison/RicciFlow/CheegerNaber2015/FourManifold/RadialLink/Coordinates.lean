import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Dilation
import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Level

/-! Radius and angular coordinates for the true radial flow on the punctured limit ball. -/
noncomputable section
open Set Manifold TopologicalSpace Metric Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
local notation:max "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- Actual marked distance restricted to the punctured ball. -/
def markedRadius (b : Y) (x : puncturedFourBall b) : ℝ := dist x.val b

theorem markedRadius_pos (x : puncturedFourBall b) : 0 < markedRadius b x := x.property.1

theorem sq_markedRadius (x : puncturedFourBall b) :
    markedRadius b x ^ 2 = radialPotential b x := rfl

/-- The marked distance itself is smooth everywhere on the punctured ball. -/
theorem SmoothRadialRegion.smooth_markedRadius (S : SmoothRadialRegion b) :
    letI := S.atlas; ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (markedRadius b) := by
  let := S.atlas
  have he : markedRadius b = Real.sqrt ∘ radialPotential b := by
    funext x
    exact (Real.sqrt_sq (markedRadius_pos x).le).symm
  rw [he]
  exact fun x => (Real.contDiffAt_sqrt (sq_pos_of_pos (markedRadius_pos x)).ne').contMDiffAt.comp
    x (S.smooth x)

/-- The marked open shell in the original metric topology. -/
def radialShell (b : Y) (a c : ℝ) : Opens (puncturedFourBall b) :=
  ⟨{x | markedRadius b x ∈ Ioo a c},
    isOpen_Ioo.preimage (continuous_subtype_val.dist continuous_const)⟩

/-- The true Euclidean radial interval as a smooth open parameter space. -/
def radialInterval (a c : ℝ) : Opens ℝ := ⟨Ioo a c,isOpen_Ioo⟩

theorem exp_twice_log {r : ℝ} (hr : 0 < r) :
    Real.exp (2 * Real.log r) = r ^ 2 := by rw [two_mul,Real.exp_add,Real.exp_log hr,sq]

private theorem exp_neg_twice_log_mul_sq {r : ℝ} (hr : 0 < r) :
    Real.exp (2 * -Real.log r) * r ^ 2 = 1 := by
  rw [mul_neg,Real.exp_neg,exp_twice_log hr,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]

namespace RadialDilation
variable {S : SmoothRadialRegion b} {a c : ℝ}
  (D : RadialDilation S (a ^ 2) (c ^ 2)) (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
include D ha ha₁ hc₁

/-- Dilating the unit link to a positive shell reaches exactly the required marked distance. -/
theorem radius_flow_unit (r : radialInterval a c) (z : radialUnitLink b) :
    markedRadius b (D.flow (Real.log r.val) z.val) = r.val := by
  have h : a < r.val ∧ r.val < c := r.property
  have hr := ha.trans h.1
  have he := D.radial z.val (Real.log r.val)
    (show radialPotential b z.val ∈ Icc (a ^ 2) (c ^ 2) by
      rw [z.property]; constructor <;> nlinarith)
    (by rw [z.property,mul_one,exp_twice_log hr]; constructor <;> nlinarith)
  rw [z.property,mul_one,exp_twice_log hr,← sq_markedRadius] at he
  nlinarith [markedRadius_pos (D.flow (Real.log r.val) z.val)]

/-- Scaling by the reciprocal of marked radius lands exactly on the original unit link. -/
theorem unit_flow_radius (x : radialShell b a c) :
    radialPotential b (D.flow (-Real.log (markedRadius b x.val)) x.val) = 1 := by
  let r := markedRadius b x.val
  have h : a < r ∧ r < c := x.property
  have he : Real.exp (2 * -Real.log r) * radialPotential b x.val = 1 :=
    exp_neg_twice_log_mul_sq (markedRadius_pos x.val)
  exact (D.radial x.val _ (show radialPotential b x.val ∈ Icc (a ^ 2) (c ^ 2) by
    change a ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ c ^ 2; constructor <;> nlinarith)
    (by rw [he]; constructor <;> nlinarith)).trans he

/-- Smooth radial coordinates between the entire marked shell and the unit level times the
radial interval. The time-independent angular coordinate comes from the same cutoff flow. -/
def shellDiffeomorph :
    letI := S.atlas; letI := S.linkAtlas
    (radialInterval a c × radialUnitLink b) ≃ₘ⟮𝓘(ℝ).prod (𝓡 3), 𝓡 4⟯ radialShell b a c := by
  let := S.atlas
  let := S.linkAtlas
  let F := fun p : radialInterval a c × radialUnitLink b => D.flow (Real.log p.1.val) p.2.val
  have hf (p) : F p ∈ radialShell b a c := by
    change markedRadius b (D.flow _ _) ∈ Ioo a c
    rw [D.radius_flow_unit ha ha₁ hc₁ p.1 p.2]
    exact p.1.property
  let G := fun x : radialShell b a c => D.flow (-Real.log (markedRadius b x.val)) x.val
  let F' := fun p => (⟨F p,hf p⟩ : radialShell b a c)
  let G' := fun x : radialShell b a c => ((⟨markedRadius b x.val,x.property⟩ : radialInterval a c),
    (⟨G x,D.unit_flow_radius ha ha₁ hc₁ x⟩ : radialUnitLink b))
  have hln (r : radialInterval a c) : 0 < r.val := ha.trans r.property.1
  refine ⟨⟨F',G',?_,?_⟩,?_,?_⟩
  · intro p
    apply Prod.ext <;> apply Subtype.ext
    · exact D.radius_flow_unit ha ha₁ hc₁ p.1 p.2
    · change D.flow (-Real.log (markedRadius b (F p))) (D.flow (Real.log p.1.val) p.2.val) = p.2.val
      rw [show markedRadius b (F p) = p.1.val from D.radius_flow_unit ha ha₁ hc₁ p.1 p.2,
        ← D.add,add_neg_cancel,D.zero]
  · intro x
    apply Subtype.ext
    change D.flow (Real.log (markedRadius b x.val))
      (D.flow (-Real.log (markedRadius b x.val)) x.val) = x.val
    rw [← D.add,neg_add_cancel,D.zero]
  · apply (ContMDiff.subtypeVal_comp_iff (radialShell b a c) F').mp
    have hlog : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : radialInterval a c => Real.log r.val) := fun r =>
      (Real.contDiffAt_log.mpr (hln r).ne').contMDiffAt.comp r (contMDiff_subtype_val r)
    exact D.smooth.comp ((hlog.comp contMDiff_fst).prodMk (S.linkImmersion.1.comp contMDiff_snd))
  · have hr := S.smooth_markedRadius.comp (contMDiff_subtype_val (U := radialShell b a c))
    have hlog : ContMDiff (𝓡 4) 𝓘(ℝ) ∞
        (fun x : radialShell b a c => Real.log (markedRadius b x.val)) := fun x =>
      (Real.contDiffAt_log.mpr (markedRadius_pos x.val).ne').contMDiffAt.comp x (hr x)
    exact ((ContMDiff.subtypeVal_comp_iff (radialInterval a c) _).mp hr).prodMk
      ((S.contMDiff_link_iff _).2
      (D.smooth.comp (hlog.neg.prodMk contMDiff_subtype_val)))

end RadialDilation
end DifferentialGeometry.FourManifold
