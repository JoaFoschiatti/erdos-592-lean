import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s5 : Sector := tomaSector% "datos/U-s5.sec"
private theorem s5f0 : s5.bien maestro := by decide +kernel
private theorem s5f1 : s5.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s5f2 : s5.busca maestro s5.grupo.t.a s5.grupo.d.a s5.grupo.a := by decide +kernel
private theorem s5f3 : s5.busca maestro s5.grupo.t.b s5.grupo.d.b s5.grupo.l := by decide +kernel
private theorem s5f4 : s5.busca maestro s5.grupo.t.c s5.grupo.d.c s5.grupo.c := by decide +kernel
private theorem s5f5 : enlaza maestro s5.grupo.t s5.grupo.d 1 s5.grupo.u := by decide +kernel
private theorem s5f6 : enlaza maestro s5.grupo.t s5.grupo.d 2 s5.grupo.v := by decide +kernel
private theorem s5f7 : enlaza maestro s5.grupo.t s5.grupo.d 3 s5.grupo.w := by decide +kernel
private theorem s5f8 : exporta maestro s5.grupo.k s5.grupo.t s5.grupo.p := by decide +kernel

private theorem control5 : Completa maestro s5 :=
  ⟨s5f0,s5f1,s5f2,s5f3,s5f4,s5f5,s5f6,s5f7,s5f8⟩

noncomputable def bloque5 : Lote := ⟨s5.grupo.k,s5.grupo.p⟩
theorem valida5 : Lote.vale maestro bloque5 := control5.serie
#print axioms valida5

end Particion592.Nucleo.Superior
