import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s43 : Sector := tomaSector% "datos/U-s43.sec"
private theorem s43f0 : s43.bien maestro := by decide +kernel
private theorem s43f1 : s43.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s43f2 : s43.busca maestro s43.grupo.t.a s43.grupo.d.a s43.grupo.a := by decide +kernel
private theorem s43f3 : s43.busca maestro s43.grupo.t.b s43.grupo.d.b s43.grupo.l := by decide +kernel
private theorem s43f4 : s43.busca maestro s43.grupo.t.c s43.grupo.d.c s43.grupo.c := by decide +kernel
private theorem s43f5 : enlaza maestro s43.grupo.t s43.grupo.d 1 s43.grupo.u := by decide +kernel
private theorem s43f6 : enlaza maestro s43.grupo.t s43.grupo.d 2 s43.grupo.v := by decide +kernel
private theorem s43f7 : enlaza maestro s43.grupo.t s43.grupo.d 3 s43.grupo.w := by decide +kernel
private theorem s43f8 : exporta maestro s43.grupo.k s43.grupo.t s43.grupo.p := by decide +kernel

private theorem control43 : Completa maestro s43 :=
  ⟨s43f0,s43f1,s43f2,s43f3,s43f4,s43f5,s43f6,s43f7,s43f8⟩

noncomputable def bloque43 : Lote := ⟨s43.grupo.k,s43.grupo.p⟩
theorem valida43 : Lote.vale maestro bloque43 := control43.serie
#print axioms valida43

end Particion592.Nucleo.Superior
