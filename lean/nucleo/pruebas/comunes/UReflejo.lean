import UFinal
import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def suZ : Pliego := tomaPliego% "datos/U-fin.esp"
private theorem suIf0 : cumpleCero maestro.n suZ.x suZ.valor := by decide +kernel
private theorem suIf1 : buscar maestro 1 Final.mascara suZ.x.pred suZ.x.bruto suZ.x.direcciones := by decide +kernel
private theorem suIf2 : verificarArco maestro suZ.x suZ.y suZ.valor 1 suZ.d.a := by decide +kernel
private theorem suIf3 : verificarArco maestro suZ.x suZ.y suZ.valor 2 suZ.d.b := by decide +kernel
private theorem suIf4 : verificarArco maestro suZ.x suZ.y suZ.valor 3 suZ.d.c := by decide +kernel
private theorem suI : Movimientos maestro 1 Final.mascara suZ.x suZ.y suZ.valor suZ.d :=
  ⟨suIf0,suIf1,suIf2,suIf3,suIf4⟩
private theorem suDf0 : cumpleCero maestro.n suZ.y suZ.valor := by decide +kernel
private theorem suDf1 : buscar maestro 1 Final.mascara suZ.y.pred suZ.y.bruto suZ.y.direcciones := by decide +kernel
private theorem suDf2 : verificarArco maestro suZ.y suZ.x suZ.valor 1 suZ.e.a := by decide +kernel
private theorem suDf3 : verificarArco maestro suZ.y suZ.x suZ.valor 2 suZ.e.b := by decide +kernel
private theorem suDf4 : verificarArco maestro suZ.y suZ.x suZ.valor 3 suZ.e.c := by decide +kernel
private theorem suD : Movimientos maestro 1 Final.mascara suZ.y suZ.x suZ.valor suZ.e :=
  ⟨suDf0,suDf1,suDf2,suDf3,suDf4⟩

private theorem supar : sincronas suZ.d suZ.e := by decide +kernel
private theorem suletras : muestraE maestro suZ.x suZ.y suZ.lenguas := by decide +kernel

private noncomputable def suespejos := suZ.lenguas
private theorem sugira {A : Mundo} (h : Coinciden maestro A 1) :
    suespejos.fiel A :=
  pliego_bien (p:=suZ) suI suD (by decide +kernel) (by decide +kernel)
    supar suletras h

noncomputable def reflejo := suespejos
theorem reflejo_fiel : reflejo.fiel maestro := sugira ⟨rfl,rfl,rfl,rfl⟩
#print axioms reflejo_fiel

end Particion592.Nucleo.Superior
