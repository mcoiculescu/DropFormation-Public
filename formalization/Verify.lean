import DropFormation
import VerifyAxioms

open DropFormation.Manuscript.S03.Prop01Arithmetic

#check_dropformation_axioms tensionEndpoints, lowerEndpointParameters, upperEndpointParameters,
  lowerEndpointFloors, upperEndpointFloors, endpointSigns, exponentEndpointBounds

#check_dropformation_axioms DropFormation.Manuscript.S02.Prop01.result,
  DropFormation.Manuscript.S03.Prop01.result, DropFormation.Manuscript.S04.Lemma01.result,
  DropFormation.Manuscript.S04.Prop02.result, DropFormation.Manuscript.S06.Prop01.result,
  DropFormation.Manuscript.AppA.Lemma01.result, DropFormation.Manuscript.AppA.Lemma02.result,
  DropFormation.Manuscript.AppA.Lemma03.result,
  DropFormation.Manuscript.AppA.Lemma04.result, DropFormation.Manuscript.AppC.Lemma02.result,
  DropFormation.Manuscript.AppC.Lemma03.result, DropFormation.Manuscript.AppC.Lemma04.result,
  DropFormation.Manuscript.AppC.Lemma05.result,
  DropFormation.Manuscript.AppD.Lemma01.result, DropFormation.Manuscript.AppF.Lemma02.result,
  DropFormation.Manuscript.AppF.Lemma03.result, DropFormation.Manuscript.AppF.Lemma06.result,
  DropFormation.Manuscript.AppF.Prop01.result, DropFormation.Manuscript.AppG.Prop01.result

#check_dropformation_axioms DropFormation.Manuscript.AppA.Lemma03.at_radial_segment_end,
  DropFormation.Manuscript.AppA.Lemma03.at_periodic_cut

#check_dropformation_axioms DropFormation.Manuscript.S01.Theorem01Exterior.exterior_bounds_of_terminal,
  DropFormation.Manuscript.S01.Theorem01Exterior.hasSmoothExteriorLimit_of_terminal

#check_dropformation_axioms DropFormation.Manuscript.AppA.Lemma05.result,
  DropFormation.Manuscript.AppB.Lemma01.result,
  DropFormation.Manuscript.AppC.Lemma06.result,
  DropFormation.Manuscript.S05.Prop01.result,
  DropFormation.Manuscript.S07.Lemma02.result,
  DropFormation.Manuscript.AppF.Lemma05.result,
  DropFormation.Manuscript.AppC.Prop01.result,
  DropFormation.Manuscript.AppD.Lemma02.result,
  DropFormation.Manuscript.AppE.Lemma01.result,
  DropFormation.Manuscript.S05.Theorem02.result,
  DropFormation.Manuscript.S07.Lemma03.result,
  DropFormation.Manuscript.S07.Prop01.result,
  DropFormation.Manuscript.AppF.Lemma04.result,
  DropFormation.Manuscript.S08.Prop01.result,
  DropFormation.Manuscript.S01.Theorem01.result

#check_dropformation_namespace DropFormation
