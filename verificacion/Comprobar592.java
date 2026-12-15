import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.function.*;

/**
 * Segunda comprobación de los certificados de las tres lecturas.
 * Requiere Java 17 o posterior. No invoca el programa C++ ni un solucionador.
 * El estado inicial de un autómata determinista es siempre el número 0.
 */
public final class Comprobar592 {
    private static int linea, perfiles, dobles, casos;
    private static String archivo;
    private static void pedir(boolean p, String causa) {
        if (!p) throw new IllegalArgumentException(archivo + ", línea " + linea + ". " + causa);
    }
    private static int num(String s) {
        int z = Integer.parseInt(s);
        pedir(-100000000 < z && z < 100000000, "Número fuera del formato");
        return z;
    }
    private static int[] enteros(StringTokenizer tok) {
        int[] r = new int[tok.countTokens()];
        for (int i = 0; i < r.length; i++) r[i] = num(tok.nextToken());
        return r;
    }
    private static final class Lista {
        int[] a = new int[16];
        int n;
        void poner(int x) {
            if (n == a.length) a = Arrays.copyOf(a, Math.multiplyExact(2, n));
            a[n++] = x;
        }
        int[] datos() { return Arrays.copyOf(a,n); }
    }
    @FunctionalInterface interface Paso<T> { T ir(T estado, int letra); }

    /** Cuatro enteros por estado. Indicador de aceptación y tres sucesores. */
    private record AFD(int[] t) {
        int tam() { return t.length / 4; }
        int ir(int q, int x) { return t[4*q+x]; }
        boolean acepta(int q) { return t[4*q] == 1; }
        boolean vacio() {
            for (int q=0; q<tam(); q++) if (acepta(q)) return false;
            return true;
        }
        static <T> AFD desde(T inicio, Predicate<T> fin, Paso<T> paso) {
            Map<T,Integer> ids = new HashMap<>();
            ArrayList<T> cola = new ArrayList<>();
            Lista datos = new Lista();
            Function<T,Integer> agregar = u -> ids.computeIfAbsent(u, e -> {
                cola.add(e);
                return cola.size()-1;
            });
            agregar.apply(inicio);
            for (int i=0; i<cola.size(); i++) {
                T a = cola.get(i);
                datos.poner(fin.test(a) ? 1 : 0);
                for (int x=1; x<=3; x++) datos.poner(agregar.apply(paso.ir(a,x)));
            }
            return new AFD(datos.datos()).reducir();
        }
        AFD inverso() {
            BitSet finales = new BitSet();
            for (int i=0; i<tam(); i++) if (acepta(i)) finales.set(i);
            return desde(finales, u -> u.get(0), (u,l) -> {
                BitSet v = new BitSet();
                for (int q=0; q<tam(); q++) if (u.get(ir(q,l))) v.set(q);
                return v;
            });
        }
        AFD inter(AFD b) { return producto(b,false); }
        AFD quitar(AFD b) { return producto(b,true); }
        AFD producto(AFD b, boolean diferencia) {
            int m=b.tam();
            int[] id = new int[Math.multiplyExact(tam(), m)];
            Lista cola = new Lista(), r = new Lista();
            cola.poner(0); id[0]=1;
            for (int h=0; h<cola.n; h++) {
                int u=cola.a[h]/m, v=cola.a[h]%m;
                r.poner(acepta(u) && b.acepta(v)!=diferencia ? 1 : 0);
                for (int x=1; x<=3; x++) {
                    int z=ir(u,x)*m+b.ir(v,x);
                    if (id[z]==0) { cola.poner(z); id[z]=cola.n; }
                    r.poner(id[z]-1);
                }
            }
            return new AFD(r.datos()).reducir();
        }

        /** Refinamiento por preimágenes. Cada bloque de la partición ocupa un intervalo
         * en orden[]. Al escindirlo se pone en la cola la parte de menor tamaño. */
        AFD reducir() {
            int n=tam();
            int[] color=new int[n], orden=new int[n], pos=new int[n], ini=new int[n+1],
                fin=new int[n+1], marcados=new int[n+1], ocupa=new int[n], copia=new int[n],
                cola=new int[n+1];
            int neg=0,si=n;
            for (int q=0; q<n; q++) {
                color[q]=acepta(q)?1:0;
                int h=acepta(q)?--si:neg++;
                orden[h]=q; pos[q]=h;
            }
            if (si==0 || neg==n) return new AFD(new int[]{si==0?1:0,0,0,0});
            fin[0]=ini[1]=neg; fin[1]=n;
            int[] entrada=new int[3*n], proximo=new int[3*n];
            for (int q=0; q<n; q++) for (int l=0; l<3; l++) {
                int k=3*ir(q,1+l)+l;
                proximo[3*q+l]=entrada[k]; entrada[k]=q+1;
            }
            int c=2, pendientes=1; cola[0]=neg<n-neg?0:1;
            for (int k=0; k<pendientes; k++) {
                int celda=cola[k], largo=fin[celda]-ini[celda];
                System.arraycopy(orden,ini[celda],copia,0,largo);
                for (int l=0; l<3; l++) {
                    int h=0;
                    for (int z=0; z<largo; z++) {
                        for (int u=entrada[3*copia[z]+l];u!=0;u=proximo[3*(u-1)+l]) {
                            int q=u-1, g=color[q];
                            if (marcados[g]==0) ocupa[h++]=g;
                            int a=ini[g]+marcados[g]++, b=pos[q], v=orden[a];
                            orden[a]=q; pos[q]=a; orden[b]=v; pos[v]=b;
                        }
                    }
                    for (int y=0; y<h; y++) {
                        int g=ocupa[y], mid=ini[g]+marcados[g];
                        marcados[g]=0;
                        if (mid==fin[g]) continue;
                        if (mid-ini[g] <= fin[g]-mid) {
                            ini[c]=ini[g]; fin[c]=mid; ini[g]=mid;
                        } else {
                            ini[c]=mid; fin[c]=fin[g]; fin[g]=mid;
                        }
                        for (int j=ini[c];j<fin[c];j++) color[orden[j]]=c;
                        cola[pendientes++]=c++;
                    }
                }
            }
            int origen=color[0];
            for (int i=0;i<n;i++) color[i]=color[i]==origen ? 0 : color[i]==0 ? origen : color[i];
            // La propia proyección al cociente certifica equivalencia, aun si no es mínimo.
            int[] r=new int[4*c]; Arrays.fill(r,-1);
            for (int i=0; i<n; i++) for (int x=0;x<=3;x++) {
                int j=4*color[i]+x;
                int v=x==0?t[4*i]:color[ir(i,x)];
                if (r[j]!=-1 && r[j]!=v) throw new AssertionError("Cociente incompatible");
                r[j]=v;
            }
            return new AFD(r);
        }
        /** Imagen de un conjunto de estados por todas las palabras de 'texto'. */
        BitSet pasar(BitSet inicios, AFD texto) {
            int m=texto.tam();
            BitSet visto=new BitSet(), fin=new BitSet(); Lista cola=new Lista();
            for (int i=inicios.nextSetBit(0);i>=0;i=inicios.nextSetBit(i+1)) {
                cola.poner(i*m); visto.set(i*m);
            }
            for (int k=0; k<cola.n; k++) {
                int p=cola.a[k]/m, q=cola.a[k]%m;
                if (texto.acepta(q)) fin.set(p);
                for (int x=1; x<=3; x++) {
                    int z=Math.addExact(Math.multiplyExact(ir(p,x),m),texto.ir(q,x));
                    if (!visto.get(z)) { visto.set(z); cola.poner(z); }
                }
            }
            return fin;
        }
    }

    /** Asignamos un vértice a cada símbolo por su posición en el par.
     * La paridad sigue de una fase a otra y se comprueba en las dobles. */
    private record Fase(int inicial, int ausente, int doble, int[] tope, boolean pasa,
                        int cotaAnterior, boolean recibe, boolean ultima) {}
    private record Lectura(int turno, BitSet posibles) {}
    private static final class Perfil {
        final ArrayList<Fase> fases=new ArrayList<>();
        Perfil(String texto) {
            pedir(!texto.isEmpty() && texto.length()%3==0, "Perfil incompleto");
            int a=0,b=1,c=2, minimo=1;
            boolean cubierto=false;
            for (int j=0; j<texto.length(); j+=3) {
                char nombre=texto.charAt(j);
                boolean fin=j+3==texto.length(), da=Character.isUpperCase(nombre);
                int d="abc".indexOf(Character.toLowerCase(nombre));
                pedir((d==a || d==b) && (!fin || d==2 && !da), "Doble inválida");
                int[] p=new int[3]; int id=j+1;
                for (int v=0;v<3;v++) if (v!=c) {
                    p[v]=texto.charAt(id++)-'0';
                    pedir(p[v]>=1 && p[v]<=4, "Tope inválido");
                }
                fases.add(new Fase(a,c,d,p,da,minimo,cubierto,fin));
                a=d==a?b:a; b=c; c=d;
                cubierto=da; minimo=p[a];
            }
            perfiles++; dobles=Math.max(dobles,fases.size()-1);
        }
        // El par se identifica por el vértice omitido. Un tramo pasivo sin
        // doble para este par no lee nada, salvo la cola AB en la última fase.
        int comienzo(int j, int omitido) {
            while (j<fases.size()) {
                Fase p=fases.get(j);
                if (p.ultima || p.doble!=omitido) break;
                j++;
            }
            return j*9+8;
        }
        Lectura paso(Lectura q,int letra, int omitido) {
            int actor=q.turno==0 ? (omitido==0?1:0) : (omitido==2?1:2);
            int h=Math.min(letra,4); boolean finaliza=letra==5;
            BitSet nuevos=new BitSet();
            for (int z=q.posibles.nextSetBit(0);z>=0;z=q.posibles.nextSetBit(z+1)) {
                int i=z/9; if (i>=fases.size()) continue;
                Fase f=fases.get(i);
                int d=f.doble, otro=3-d-f.ausente;
                boolean empieza=z%9==8;
                if (omitido==d) {
                    // AB residual.
                    if (!empieza || (actor==otro && h>=f.tope[otro])) {
                        nuevos.set(finaliza?comienzo(i+1,omitido):9*i);
                    }
                } else if (omitido==otro) {
                    if (actor==d && finaliza==f.ultima && (h==4 || h==f.tope[d]))
                        nuevos.set(comienzo(i+1,omitido));
                } else {
                    // El par activo. Se conservan los actores con un máximo por alcanzar.
                    if (empieza && (actor!=f.inicial || h<f.cotaAnterior ||
                            f.recibe && h!=4 && h!=f.cotaAnterior)) continue;
                    if (h!=4 && h>f.tope[actor] && !(empieza && f.recibe)) continue;
                    int falta=empieza ? ((f.tope[d]!=4 ? 1<<d : 0) |
                            (f.pasa && f.tope[otro]!=4 ? 1<<otro : 0)) : z%9;
                    if (h>=f.tope[actor]) falta&=~(1<<actor);
                    if (!finaliza) nuevos.set(9*i+falta);
                    if (actor==d && finaliza==f.ultima && falta==0)
                        nuevos.set(comienzo(i+1,omitido));
                }
            }
            return new Lectura(q.turno^1,nuevos);
        }
        AFD par(int omitido) {
            BitSet s=new BitSet(); s.set(comienzo(0,omitido));
            Lectura entrada=paso(paso(new Lectura(0,s),4,omitido),4,omitido);
            return AFD.desde(entrada, q -> paso(q,5,omitido).posibles.get(9*fases.size()+8),
                             (q,l) -> paso(q,l,omitido));
        }
        AFD lenguaje() { return par(0).inter(par(1)).inter(par(2)); }
    }

    // Para la primera parte bastan los lenguajes descritos en el archivo.
    // La cobertura total se ensaya al final sobre el alfabeto de tres letras.
    private record Res(int lado,int x,int y,int primero,int ultimo,boolean juntos) {}
    private static boolean sirve(int pedido,int valor) { return pedido==0 || pedido==valor; }
    private static AFD clase(int[] h) {
        pedir(h.length==6 && h[4]>=0 && h[4]<=2,"Clase mal escrita");
        return AFD.desde(new Res(0,0,0,0,0,false),
            r -> r.lado==1 && sirve(h[0],r.x) && sirve(h[1],r.y) &&
                 sirve(h[2],r.primero) && sirve(h[3],r.ultimo) && sirve(h[4],r.juntos?2:1),
            (r,l) -> new Res(1-r.lado,r.lado==0?Math.max(l,r.x):r.x,
                    r.lado==1?Math.max(l,r.y):r.y,
                    r.primero==0?l:r.primero,l,r.juntos || r.ultimo==3 && l==3));
    }
    private record Origen(int lado, char inicio, char fin, boolean varios, boolean cambio) {}
    private record Ausencia(int lado,int anterior,int penultimo,boolean mayor,boolean fallo) {}
    private static AFD categoria(String tipo) {
        if (tipo.equals("XX")||tipo.equals("XY")||tipo.equals("YX")) {
            AFD especial=AFD.desde(new Origen(0,'-','-',false,false),
                a -> a.inicio==tipo.charAt(0) && a.fin==tipo.charAt(1) &&
                     (!a.varios || tipo.equals("XX")),
                (a,l) -> {
                    char c=a.lado==0?'X':'Y';
                    boolean giro=l==3 && a.fin!='-' && c!=a.fin;
                    return new Origen(a.lado^1,l==3 && a.inicio=='-'?c:a.inicio,
                            l==3?c:a.fin,a.varios || giro && a.cambio,a.cambio || giro);
                });
            return especial.inter(clase(new int[]{3,3,1,2,1,0}));
        }
        pedir(tipo.matches("[A-G][12]"),"Categoría desconocida");
        AFD especial=AFD.desde(new Ausencia(0,0,0,false,false), a -> !a.fallo, (a,l) -> {
            boolean x=a.lado==0;
            boolean error=switch (tipo.charAt(0)) {
                case 'A' -> x && l==2;
                case 'B' -> !x && l==2;
                case 'C' -> !x && l==1;
                case 'D' -> x && !a.mayor && l==2;
                case 'E' -> !x && a.anterior==1 && l==2;
                case 'F' -> x && a.penultimo==1 && l==2;
                case 'G' -> !x && a.penultimo==1 && l==2;
                default -> throw new AssertionError();
            };
            return new Ausencia(1-a.lado,l,a.anterior,a.mayor || x && l>1,a.fallo||error);
        });
        return especial.inter(clase(new int[]{3,3,1,tipo.charAt(1)-'0',1,0}));
    }
    private static AFD mascara(String t) {
        int n=t.length();
        int[] jump=new int[n]; char[] letra=new char[n];
        BitSet dos=new BitSet();
        for (int i=0;i<n;) {
            if (t.charAt(i)=='*') {
                pedir(i+2<n,"Falta una pareja");
                dos.set(i);
                letra[i]=t.charAt(i+1); jump[i]=i+1;
                letra[i+1]=t.charAt(i+2); jump[i+1]=i;
                i+=3;
            } else {
                letra[i]=t.charAt(i); jump[i]=i+1; i++;
            }
        }
        UnaryOperator<BitSet> cierre = s -> {
            for (int i=s.nextSetBit(0);i>=0;i=s.nextSetBit(i+1)) if (dos.get(i)) s.set(i+3);
            return s;
        };
        BitSet s=new BitSet();s.set(0);
        return AFD.desde(cierre.apply(s), u->u.get(n), (u,l)->{
            BitSet v=new BitSet();
            for(int i=u.nextSetBit(0);i>=0 && i<n;i=u.nextSetBit(i+1)) {
                char a=letra[i];
                pedir("123?a".indexOf(a)>=0,"Máscara inválida");
                if(a=='?' || a=='a' && l<3 || l==a-'0') v.set(jump[i]);
            }
            return cierre.apply(v);
        });
    }
    private static AFD verificarLista(BufferedReader f,int n,AFD lengua) throws IOException {
        pedir(n>0,"Lista vacía");
        for (int i=0; i<n; i++) {
            String t=f.readLine(); linea++;
            pedir(t!=null,"Falta un perfil");
            lengua=lengua.quitar(new Perfil(t.strip()).lenguaje());
        }
        pedir(lengua.vacio(),"La lista de perfiles no cubre su dominio");
        return lengua;
    }
    private static AFD primero(Path ruta, AFD resto) throws IOException {
        archivo=ruta.toString(); linea=0;
        Map<String,AFD> faltan=new TreeMap<>();
        try (BufferedReader f=Files.newBufferedReader(ruta,StandardCharsets.US_ASCII)) {
            for (String s=f.readLine();s!=null;s=f.readLine()) {
                linea++;
                if (Character.isDigit(s.charAt(0))) {
                    int[] resumen=enteros(new StringTokenizer(s));
                    AFD dom=clase(resumen);
                    verificarLista(f,resumen[5],dom);
                    resto=resto.quitar(dom);
                } else {
                    StringTokenizer t=new StringTokenizer(s);
                    String tipo=t.nextToken();
                    AFD universo=categoria(tipo);
                    AFD parte=universo.inter(mascara(t.nextToken()));
                    int n=num(t.nextToken());
                    pedir(!t.hasMoreTokens(),"Cabecera de lista inválida");
                    verificarLista(f,n,parte);
                    faltan.put(tipo,faltan.getOrDefault(tipo,universo).quitar(parte));
                    resto=resto.quitar(parte);
                }
            }
        }
        for (var e:faltan.entrySet()) pedir(e.getValue().vacio(),"Lista incompleta "+e.getKey());
        System.out.println("Primer certificado comprobado. Perfiles "+perfiles+", cota "+dobles);
        return resto;
    }

    private record Pos(int lado, int ultimo) {}
    private record Marca(int paridad, int visto, int opciones) {}
    private static final class Particion {
        final int l;
        final String etiquetas,mascaras;
        final AFD[] tramos;
        final String nombre;
        int mayores=0;
        final Map<Integer,Integer> col=new HashMap<>();
        final Map<Integer,AFD> tabla=new HashMap<>();
        final ArrayList<int[]> pruebas=new ArrayList<>();
        byte[] valores;
        Particion(String nombre) {
            this.nombre=nombre;
            StringTokenizer t=new StringTokenizer(nombre);
            pedir(t.nextToken().equals("caso"),"Falta la cabecera");
            l=num(t.nextToken());
            etiquetas=t.nextToken();mascaras=t.nextToken();
            pedir(!t.hasMoreTokens() && (l==1 || l==2) && etiquetas.matches("[01]+") &&
                    etiquetas.length()<30 && mascaras.matches("[0123]+") &&
                    mascaras.length()==etiquetas.length()+1,"Cabecera no válida");
            tramos=new AFD[mascaras.length()];
            for(int j=0;j<tramos.length;j++) tramos[j]=segmento(j);
            pruebas.add(null);
        }
        int lado(int j) { return etiquetas.charAt(j)-'0'; }
        boolean dentro(int j,int paridad) {
            return ((mascaras.charAt(j)-'0') & (1<<paridad))!=0;
        }
        AFD segmento(int j) {
            int inicio=j==0?0:1-lado(j-1);
            boolean ultimo=j==etiquetas.length();
            int proximo=ultimo?1:lado(j);
            Pos pozo=new Pos(-1,-1);
            return AFD.desde(new Pos(inicio,0), u->u.lado==proximo &&
                    u.ultimo>0 && u.ultimo<3 && (!ultimo || l==u.ultimo),
                    (u,x)->{
                        if (u.lado<0 || u.ultimo==0 && j==0 && x!=1) return pozo;
                        if (x==3 && (u.ultimo==0 || u.ultimo==3 || !dentro(j,u.lado))) return pozo;
                        return new Pos(1-u.lado,x);
                    });
        }
        // Reconoce sobre la palabra completa las descomposiciones autorizadas.
        // 'visto' recuerda la última letra. Las letras 3 se asignan, a elección,
        // a una posición distinguida o al tramo que se estaba leyendo.
        AFD total() {
            Marca pozo=new Marca(-1,-1,0);
            int k=etiquetas.length();
            return AFD.desde(new Marca(0,0,1),
                    a->a.paridad==1 && a.visto==l && (a.opciones & (1<<k))!=0,
                    (a,x)->{
                        if(a.paridad<0 || (a.visto==0 && x!=1) || (a.visto==3 && x==3)) return pozo;
                        int n=a.opciones;
                        if (x==3) {
                            n=0;
                            for(int j=0;j<=k;j++) if ((a.opciones & (1<<j))!=0) {
                                if(dentro(j,a.paridad)) n|=1<<j;
                                if(j<k && lado(j)==a.paridad)n|=1<<(j+1);
                            }
                        }
                        return n==0?pozo:new Marca(a.paridad^1,x,n);
                    });
        }
        void definir(int[] a) {
            int j=a[0],id=a[1],n=a[2];
            pedir(j>=0 && j<tramos.length && id>0 && !col.containsKey(id) && n>0 &&
                    a.length==4*n+3 && n<=10000 && id<=10000000 && valores==null,
                    "Definición incorrecta");
            mayores=Math.max(mayores,id);
            int[] v=Arrays.copyOfRange(a,3,a.length);
            for(int i=0; i<v.length; i++)
                pedir(v[i]>=0 && v[i]<(i%4==0?2:n),"Índice fuera del autómata");
            col.put(id,j); tabla.put(id,tramos[j].inter(new AFD(v)));
        }
        void local(int[] lits) {
            pedir(lits.length!=0,"Cláusula local vacía");
            int j=col.get(Math.abs(lits[0])); AFD r=tramos[j];
            for (int l:lits) {
                int id=Math.abs(l);pedir(l!=0 && col.get(id)==j,"Tramos distintos");
                r=l<0?r.inter(tabla.get(id)):r.quitar(tabla.get(id));
            }
            pedir(r.vacio(),"La cláusula local no vale para todo el tramo");
            pruebas.add(lits);
        }
        void cubrir(String s,int[] lits) {
            boolean alReves=s.startsWith("~");
            Perfil perfil=new Perfil(alReves?s.substring(1):s);
            AFD[] palabras=tramos.clone();
            for (int l:lits) {
                pedir(l<0,"El perfil exige literales negativos");
                int j=col.get(-l);
                palabras[j]=palabras[j].inter(tabla.get(-l));
            }
            // Al invertir toda la palabra se invierte la sucesión de tramos
            // y también cada uno de ellos. Los treses intermedios no cambian.
            if (alReves) {
                AFD[] antes=palabras;
                palabras=new AFD[antes.length];
                for (int j=0;j<antes.length;j++)
                    palabras[antes.length-1-j]=antes[j].inverso();
            }
            // Llevamos los posibles estados de cada par, sin formar su producto.
            for (int v=0; v<3; v++) {
                AFD a=perfil.par(v);
                BitSet q=new BitSet();q.set(0);
                for (int j=0;j<palabras.length;j++) {
                    if (j>0) {
                        BitSet u=new BitSet();
                        for(int z=q.nextSetBit(0);z>=0;z=q.nextSetBit(z+1))u.set(a.ir(z,3));
                        q=u;
                    }
                    q=a.pasar(q,palabras[j]);
                }
                for(int z=q.nextSetBit(0); z>=0; z=q.nextSetBit(z+1))
                    pedir(a.acepta(z),"El perfil no admite una de las palabras permitidas");
            }
            pruebas.add(lits);
        }
        void deducir(int[] a) {
            if (valores==null) valores=new byte[mayores+1];
            Arrays.fill(valores,(byte)0);
            int j=0;
            while (j<a.length && a[j]!=0) {
                int id=Math.abs(a[j]);
                pedir(col.containsKey(id) && valores[id]==0,"Conclusión mal formada");
                valores[id]=(byte)-Integer.signum(a[j++]);
            }
            int[] resultado=Arrays.copyOf(a,j);
            pedir(j<a.length-2 && a[j]==0 && a[a.length-1]==0,"Deducción incompleta");
            boolean contradiccion=false;
            while (++j<a.length-1) {
                pedir(a[j]>0 && a[j]<pruebas.size() && !contradiccion,"Antecedente inválido");
                int unidad=0;
                for (int l:pruebas.get(a[j])) {
                    int signo=valores[Math.abs(l)]*Integer.signum(l);
                    pedir(signo<=0,"Antecedente satisfecho");
                    if (signo==0) {
                        pedir(unidad==0,"El antecedente no es unitario");
                        unidad=l;
                    }
                }
                if (unidad==0) contradiccion=true;
                else valores[Math.abs(unidad)]=(byte)Integer.signum(unidad);
            }
            pedir(contradiccion,"No hay contradicción");
            pruebas.add(resultado);
        }
        void ejecutar(BufferedReader f) throws IOException {
            int n=perfiles;
            for (;;) {
                String s=f.readLine();linea++;pedir(s!=null,"Falta el final del caso");
                if (s.equals("fin")) break;
                StringTokenizer t=new StringTokenizer(s);String tipo=t.nextToken();
                int[] v=enteros(t);
                switch (tipo) {
                    case "@" -> definir(v);
                    case "+" -> local(v);
                    case "r" -> deducir(v);
                    default -> cubrir(tipo,v);
                }
            }
            pedir(pruebas.size()>1 && pruebas.get(pruebas.size()-1).length==0,
                    "Falta una cláusula vacía final");
            casos++;
            System.out.println(nombre+" verificado. Perfiles "+(perfiles-n));
        }
    }
    private static AFD segundo(Path ruta,AFD resto) throws IOException {
        archivo=ruta.toString(); linea=0;
        try (var f=Files.newBufferedReader(ruta,StandardCharsets.US_ASCII)) {
            for (String nombre=f.readLine();nombre!=null;nombre=f.readLine()) {
                linea++;
                Particion p=new Particion(nombre);p.ejecutar(f);
                resto=resto.quitar(p.total());
            }
        }
        return resto;
    }
    public static void main(String[] args) throws IOException {
        if (args.length<2) throw new IllegalArgumentException("Uso: Comprobar592 perfiles.txt factores.txt [más certificados]");
        AFD impares=AFD.desde(0, i->i==1,(i,l)->i^1);
        AFD resto=primero(Path.of(args[0]),impares);
        for(int k=1;k<args.length;k++)resto=segundo(Path.of(args[k]),resto);
        // Queda por cubrir w exactamente si no se cubrió w ni su reflejo.
        resto=resto.inter(resto.inverso());
        System.out.println("Casos por tramos "+casos+", perfiles totales "+perfiles+", cota "+dobles);
        if (!resto.vacio()) {
            System.out.println("Cobertura parcial. El lenguaje restante tiene "+resto.tam()+" estados.");
            System.exit(2);
        }
        System.out.println("Cobertura completa de todas las palabras impares.");
    }
}
