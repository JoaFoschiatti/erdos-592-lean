import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s1 : Sector := tomaSector% "datos/U-s1.sec"
private theorem s1f0 : s1.bien maestro := by decide +kernel
private theorem s1f1 : s1.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s1f2 : s1.busca maestro s1.grupo.t.a s1.grupo.d.a s1.grupo.a := by decide +kernel
private theorem s1f3 : s1.busca maestro s1.grupo.t.b s1.grupo.d.b s1.grupo.l := by decide +kernel
private theorem s1f4 : s1.busca maestro s1.grupo.t.c s1.grupo.d.c s1.grupo.c := by decide +kernel
private theorem s1f5 : enlaza maestro s1.grupo.t s1.grupo.d 1 s1.grupo.u := by decide +kernel
private theorem s1f6 : enlaza maestro s1.grupo.t s1.grupo.d 2 s1.grupo.v := by decide +kernel
private theorem s1f7 : enlaza maestro s1.grupo.t s1.grupo.d 3 s1.grupo.w := by decide +kernel
private theorem s1f8 : exporta maestro s1.grupo.k s1.grupo.t s1.grupo.p := by decide +kernel

private theorem control1 : Completa maestro s1 :=
  ⟨s1f0,s1f1,s1f2,s1f3,s1f4,s1f5,s1f6,s1f7,s1f8⟩

noncomputable def bloque1 : Lote := ⟨s1.grupo.k,s1.grupo.p⟩
theorem valida1 : Lote.vale maestro bloque1 := control1.serie
#print axioms valida1

end Particion592.Nucleo.Superior
