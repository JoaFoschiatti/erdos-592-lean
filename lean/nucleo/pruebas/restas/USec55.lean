import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s55 : Sector := tomaSector% "datos/U-s55.sec"
private theorem s55f0 : s55.bien maestro := by decide +kernel
private theorem s55f1 : s55.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s55f2 : s55.busca maestro s55.grupo.t.a s55.grupo.d.a s55.grupo.a := by decide +kernel
private theorem s55f3 : s55.busca maestro s55.grupo.t.b s55.grupo.d.b s55.grupo.l := by decide +kernel
private theorem s55f4 : s55.busca maestro s55.grupo.t.c s55.grupo.d.c s55.grupo.c := by decide +kernel
private theorem s55f5 : enlaza maestro s55.grupo.t s55.grupo.d 1 s55.grupo.u := by decide +kernel
private theorem s55f6 : enlaza maestro s55.grupo.t s55.grupo.d 2 s55.grupo.v := by decide +kernel
private theorem s55f7 : enlaza maestro s55.grupo.t s55.grupo.d 3 s55.grupo.w := by decide +kernel
private theorem s55f8 : exporta maestro s55.grupo.k s55.grupo.t s55.grupo.p := by decide +kernel

private theorem control55 : Completa maestro s55 :=
  ⟨s55f0,s55f1,s55f2,s55f3,s55f4,s55f5,s55f6,s55f7,s55f8⟩

noncomputable def bloque55 : Lote := ⟨s55.grupo.k,s55.grupo.p⟩
theorem valida55 : Lote.vale maestro bloque55 := control55.serie
#print axioms valida55

end Particion592.Nucleo.Superior
