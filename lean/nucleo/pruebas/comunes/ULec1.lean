import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg1extra : Nat := tomaNumero% "datos/U-1.extra"
noncomputable def pg1M : Mundo := presenta baseL 1 pg1extra

private noncomputable def pg1G : Grupo := tomaGrupo% "datos/U-1.serie"
private theorem pg1Gf0 : pg1G.t.bien pg1M.n pg1M.w := by decide +kernel
private theorem pg1Gf1 : buscar pg1M pg1G.b pg1G.mascara pg1G.t.a pg1G.d.a pg1G.a := by decide +kernel
private theorem pg1Gf2 : buscar pg1M pg1G.b pg1G.mascara pg1G.t.b pg1G.d.b pg1G.l := by decide +kernel
private theorem pg1Gf3 : buscar pg1M pg1G.b pg1G.mascara pg1G.t.c pg1G.d.c pg1G.c := by decide +kernel
private theorem pg1Gf4 : enlaza pg1M pg1G.t pg1G.d 1 pg1G.u := by decide +kernel
private theorem pg1Gf5 : enlaza pg1M pg1G.t pg1G.d 2 pg1G.v := by decide +kernel
private theorem pg1Gf6 : enlaza pg1M pg1G.t pg1G.d 3 pg1G.w := by decide +kernel
private theorem reglaspg1G : Reglas pg1M pg1G :=
  ⟨pg1Gf0,pg1Gf1,pg1Gf2,pg1Gf3,pg1Gf4,pg1Gf5,pg1Gf6⟩

private noncomputable def pg1F : Placa := tomaPlaca% "datos/U-1.placa"
private theorem pg1Ff0 : pg1F.normal := by decide +kernel
private theorem pg1Ff1 : sinLetras pg1F.n pg1F.nodos := by decide +kernel
private theorem pg1Ff2 : pg1F.giros := by decide +kernel
private theorem pg1Ff3 : seguidas pg1F.m pg1F.nodos pg1F.cola pg1F.reforzar := by decide +kernel
private theorem pg1Ff4 : presenteEn pg1F.n pg1F.nodos pg1F.pago pg1F.acierto := by decide +kernel
private theorem pg1Ff5 : presenteEn pg1F.n pg1F.nodos pg1F.falta pg1F.fallo := by decide +kernel
private theorem pg1Ff6 : buscar pg1M pg1G.b pg1G.mascara pg1F.idiomas pg1F.destinos pg1F.busqueda := by decide +kernel
private theorem pg1Ff7 : saltos pg1M pg1F.n pg1F.nodos pg1F.falta pg1F.idiomas pg1F.destinos := by decide +kernel
private theorem pg1Ff8 : bordes pg1M.n pg1F.n pg1G.t pg1F.nodos pg1F.pago pg1F.cola := by decide +kernel
private theorem pg1Ff9 : pg1F.publica := by decide +kernel
private theorem listapg1F : Lista pg1M pg1G pg1F :=
  ⟨pg1Ff0,pg1Ff1,pg1Ff2,pg1Ff3,pg1Ff4,pg1Ff5,pg1Ff6,pg1Ff7,pg1Ff8,pg1Ff9⟩

private noncomputable def pg1T : TablaProducto := tomaProducto% "datos/U-1.prod"
private theorem pg1Tf0 : pg1M.w=28 := by decide +kernel
private theorem pg1Tf1 : acaba pg1M.n pg1T.t := by decide +kernel
private theorem pg1Tf2 : registro pg1M.m pg1T.inicio.cant pg1T.t pg1T.inicio.datos := by decide +kernel
private theorem pg1Tf3 : indica pg1M.m pg1T.lista pg1T.inicio.control := by decide +kernel
private theorem pg1Tf4 : carga pg1M.m pg1T.lista pg1T.t pg1T.v pg1T.completar := by decide +kernel
private theorem pg1Tf5 : buscar pg1M pg1T.b pg1T.mascara pg1T.t.a pg1T.d.x pg1T.da := by decide +kernel
private theorem pg1Tf6 : buscar pg1M pg1T.b pg1T.mascara pg1T.t.b pg1T.d.y pg1T.db := by decide +kernel
private theorem pg1Tf7 : enLetra pg1M pg1T.t pg1T.d 1 pg1T.uno := by decide +kernel
private theorem pg1Tf8 : enLetra pg1M pg1T.t pg1T.d 2 pg1T.dos := by decide +kernel
private theorem pg1Tf9 : enLetra pg1M pg1T.t pg1T.d 3 pg1T.tres := by decide +kernel
private theorem pg1Tf10 : porTres pg1M pg1T.t pg1T.v pg1T.d pg1T.separador := by decide +kernel
private theorem prodpg1T : Probada pg1M pg1T :=
  ⟨pg1Tf0,pg1Tf1,pg1Tf2,pg1Tf3,pg1Tf4,pg1Tf5,pg1Tf6,pg1Tf7,pg1Tf8,pg1Tf9,pg1Tf10⟩

private noncomputable def pg1Y0 : Coleccion Testigo := tomaTestigos% "datos/U-1-0.ped"
private theorem okpg1Y0 : pg1Y0.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y1 : Coleccion Testigo := tomaTestigos% "datos/U-1-1.ped"
private theorem okpg1Y1 : pg1Y1.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y2 : Coleccion Testigo := tomaTestigos% "datos/U-1-2.ped"
private theorem okpg1Y2 : pg1Y2.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y3 : Coleccion Testigo := tomaTestigos% "datos/U-1-3.ped"
private theorem okpg1Y3 : pg1Y3.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y4 : Coleccion Testigo := tomaTestigos% "datos/U-1-4.ped"
private theorem okpg1Y4 : pg1Y4.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y5 : Coleccion Testigo := tomaTestigos% "datos/U-1-5.ped"
private theorem okpg1Y5 : pg1Y5.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y6 : Coleccion Testigo := tomaTestigos% "datos/U-1-6.ped"
private theorem okpg1Y6 : pg1Y6.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y7 : Coleccion Testigo := tomaTestigos% "datos/U-1-7.ped"
private theorem okpg1Y7 : pg1Y7.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y8 : Coleccion Testigo := tomaTestigos% "datos/U-1-8.ped"
private theorem okpg1Y8 : pg1Y8.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

private noncomputable def pg1Y9 : Coleccion Testigo := tomaTestigos% "datos/U-1-9.ped"
private theorem okpg1Y9 : pg1Y9.todas
    (Testigo.ver columnas pg1F.carta pg1T.inicio sinGiros) := by decide +kernel

noncomputable def pg1Banco : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoP pg1Y0) (bancoP pg1Y1)) (Coleccion.rama (bancoP pg1Y2) (Coleccion.rama (bancoP pg1Y3) (bancoP pg1Y4)))) (Coleccion.rama (Coleccion.rama (bancoP pg1Y5) (bancoP pg1Y6)) (Coleccion.rama (bancoP pg1Y7) (Coleccion.rama (bancoP pg1Y8) (bancoP pg1Y9)))))

theorem pg1Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg1M A 1) :
    Acredita (Excepcion A columnas) pg1Banco := by
  have a := listapg1F.menu reglaspg1G (M:=A) h
  have u := prodpg1T.correcta (M:=A) h z
  exact (acreditar (acreditar (acreditar (aceptaP z a u (no_gira _) okpg1Y0) (aceptaP z a u (no_gira _) okpg1Y1)) (acreditar (aceptaP z a u (no_gira _) okpg1Y2) (acreditar (aceptaP z a u (no_gira _) okpg1Y3) (aceptaP z a u (no_gira _) okpg1Y4)))) (acreditar (acreditar (aceptaP z a u (no_gira _) okpg1Y5) (aceptaP z a u (no_gira _) okpg1Y6)) (acreditar (aceptaP z a u (no_gira _) okpg1Y7) (acreditar (aceptaP z a u (no_gira _) okpg1Y8) (aceptaP z a u (no_gira _) okpg1Y9)))))

#print axioms pg1Verificado

end Particion592.Nucleo.Superior
