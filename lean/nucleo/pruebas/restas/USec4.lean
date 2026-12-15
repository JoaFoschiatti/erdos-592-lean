import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s4 : Sector := tomaSector% "datos/U-s4.sec"
private theorem s4f0 : s4.bien maestro := by decide +kernel
private theorem s4f1 : s4.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s4f2 : s4.busca maestro s4.grupo.t.a s4.grupo.d.a s4.grupo.a := by decide +kernel
private theorem s4f3 : s4.busca maestro s4.grupo.t.b s4.grupo.d.b s4.grupo.l := by decide +kernel
private theorem s4f4 : s4.busca maestro s4.grupo.t.c s4.grupo.d.c s4.grupo.c := by decide +kernel
private theorem s4f5 : enlaza maestro s4.grupo.t s4.grupo.d 1 s4.grupo.u := by decide +kernel
private theorem s4f6 : enlaza maestro s4.grupo.t s4.grupo.d 2 s4.grupo.v := by decide +kernel
private theorem s4f7 : enlaza maestro s4.grupo.t s4.grupo.d 3 s4.grupo.w := by decide +kernel
private theorem s4f8 : exporta maestro s4.grupo.k s4.grupo.t s4.grupo.p := by decide +kernel

private theorem control4 : Completa maestro s4 :=
  ⟨s4f0,s4f1,s4f2,s4f3,s4f4,s4f5,s4f6,s4f7,s4f8⟩

noncomputable def bloque4 : Lote := ⟨s4.grupo.k,s4.grupo.p⟩
theorem valida4 : Lote.vale maestro bloque4 := control4.serie
#print axioms valida4

end Particion592.Nucleo.Superior
