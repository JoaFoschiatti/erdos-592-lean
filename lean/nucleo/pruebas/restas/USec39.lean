import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s39 : Sector := tomaSector% "datos/U-s39.sec"
private theorem s39f0 : s39.bien maestro := by decide +kernel
private theorem s39f1 : s39.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s39f2 : s39.busca maestro s39.grupo.t.a s39.grupo.d.a s39.grupo.a := by decide +kernel
private theorem s39f3 : s39.busca maestro s39.grupo.t.b s39.grupo.d.b s39.grupo.l := by decide +kernel
private theorem s39f4 : s39.busca maestro s39.grupo.t.c s39.grupo.d.c s39.grupo.c := by decide +kernel
private theorem s39f5 : enlaza maestro s39.grupo.t s39.grupo.d 1 s39.grupo.u := by decide +kernel
private theorem s39f6 : enlaza maestro s39.grupo.t s39.grupo.d 2 s39.grupo.v := by decide +kernel
private theorem s39f7 : enlaza maestro s39.grupo.t s39.grupo.d 3 s39.grupo.w := by decide +kernel
private theorem s39f8 : exporta maestro s39.grupo.k s39.grupo.t s39.grupo.p := by decide +kernel

private theorem control39 : Completa maestro s39 :=
  ⟨s39f0,s39f1,s39f2,s39f3,s39f4,s39f5,s39f6,s39f7,s39f8⟩

noncomputable def bloque39 : Lote := ⟨s39.grupo.k,s39.grupo.p⟩
theorem valida39 : Lote.vale maestro bloque39 := control39.serie
#print axioms valida39

end Particion592.Nucleo.Superior
