/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellProof
import RicciFlow.Bamler.Structure.ConeLimitGenConeProof
import RicciFlow.Bamler.Structure.ConeLimitGenClosing
import RicciFlow.Bamler.Structure.ConeLimitGenRadialIdentitiesProof

/-! # Theorem 15.80 in dimension `n` at the use sites, over the row-maximal slice only

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80). `splitConeLimitStatementGen'_two` / `_three` (`ConeLimitGenClosing`) with
the proper shells (`rowProperShellsGen_proved`), the Hessian ⇒ cone children
(`hessianConeChartGen_proved`, `coneLinkEinsteinGen_proved`, `coneMeasureGen_proved`,
`coneLinkOrientationGen_proved`) and the radial identities (`radialIdentitiesGen_proved`)
discharged: only the row-maximal static slice child remains as a hypothesis.
-/

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over the row-maximal
static slice child only. -/
theorem splitConeLimitStatementGen'_two_of_rowMaximal
    (hmax : ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two hmax (fun _ => radialIdentitiesGen_proved)
    (fun _ => rowProperShellsGen_proved) (fun _ => hessianConeChartGen_proved)
    (fun _ => coneMeasureGen_proved) (fun _ => coneLinkOrientationGen_proved)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over the row-maximal
static slice child only. -/
theorem splitConeLimitStatementGen'_three_of_rowMaximal
    (hmax : ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three hmax (fun _ => radialIdentitiesGen_proved)
    (fun _ => rowProperShellsGen_proved) (fun _ => hessianConeChartGen_proved)
    (fun _ => coneLinkEinsteinGen_proved) (fun _ => coneMeasureGen_proved)
    (fun _ => coneLinkOrientationGen_proved)

end RicciFlow.Bamler.Structure
