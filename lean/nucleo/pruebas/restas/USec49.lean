import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s49 : Sector := tomaSector% "datos/U-s49.sec"
private theorem s49f0 : s49.bien maestro := by decide +kernel
private theorem s49f1 : s49.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s49f2 : s49.busca maestro s49.grupo.t.a s49.grupo.d.a s49.grupo.a := by decide +kernel
private theorem s49f3 : s49.busca maestro s49.grupo.t.b s49.grupo.d.b s49.grupo.l := by decide +kernel
private theorem s49f4 : s49.busca maestro s49.grupo.t.c s49.grupo.d.c s49.grupo.c := by decide +kernel
private theorem s49f5 : enlaza maestro s49.grupo.t s49.grupo.d 1 s49.grupo.u := by decide +kernel
private theorem s49f6 : enlaza maestro s49.grupo.t s49.grupo.d 2 s49.grupo.v := by decide +kernel
private theorem s49f7 : enlaza maestro s49.grupo.t s49.grupo.d 3 s49.grupo.w := by decide +kernel
private theorem s49f8 : exporta maestro s49.grupo.k s49.grupo.t s49.grupo.p := by decide +kernel

private theorem control49 : Completa maestro s49 :=
  ⟨s49f0,s49f1,s49f2,s49f3,s49f4,s49f5,s49f6,s49f7,s49f8⟩

noncomputable def bloque49 : Lote := ⟨s49.grupo.k,s49.grupo.p⟩
theorem valida49 : Lote.vale maestro bloque49 := control49.serie
#print axioms valida49

end Particion592.Nucleo.Superior
