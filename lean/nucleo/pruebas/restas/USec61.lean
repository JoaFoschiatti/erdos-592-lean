import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s61 : Sector := tomaSector% "datos/U-s61.sec"
private theorem s61f0 : s61.bien maestro := by decide +kernel
private theorem s61f1 : s61.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s61f2 : s61.busca maestro s61.grupo.t.a s61.grupo.d.a s61.grupo.a := by decide +kernel
private theorem s61f3 : s61.busca maestro s61.grupo.t.b s61.grupo.d.b s61.grupo.l := by decide +kernel
private theorem s61f4 : s61.busca maestro s61.grupo.t.c s61.grupo.d.c s61.grupo.c := by decide +kernel
private theorem s61f5 : enlaza maestro s61.grupo.t s61.grupo.d 1 s61.grupo.u := by decide +kernel
private theorem s61f6 : enlaza maestro s61.grupo.t s61.grupo.d 2 s61.grupo.v := by decide +kernel
private theorem s61f7 : enlaza maestro s61.grupo.t s61.grupo.d 3 s61.grupo.w := by decide +kernel
private theorem s61f8 : exporta maestro s61.grupo.k s61.grupo.t s61.grupo.p := by decide +kernel

private theorem control61 : Completa maestro s61 :=
  ⟨s61f0,s61f1,s61f2,s61f3,s61f4,s61f5,s61f6,s61f7,s61f8⟩

noncomputable def bloque61 : Lote := ⟨s61.grupo.k,s61.grupo.p⟩
theorem valida61 : Lote.vale maestro bloque61 := control61.serie
#print axioms valida61

end Particion592.Nucleo.Superior
