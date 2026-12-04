import java.util.Arrays;

public final class AuthorSubtrees {
    private static int checks;
    private static int energy;
    private static int special;
    private static int bifurcations;
    private static int quarters;

    private static Block child(Block b, int component, int position) {
        int[] translated = {1, 0, 3, 2};  // SW SE NE NW to Box.toVertices
        return component == 0 ? b.subdivide1(position) : b.subdivide0(component, translated[position]);
    }

    private static void report(Block b) {
        for (int i = 0; i < 4; ++i) {
            GaussianInteger[] z = b.B[i].toGaussianVertices();
            long left = z[0].x;
            long right = z[0].x;
            long bottom = z[0].y;
            long top = z[0].y;
            for (GaussianInteger v : z) {
                left = Math.min(left, v.x);   right = Math.max(right, v.x);
                bottom = Math.min(bottom, v.y); top = Math.max(top, v.y);
            }
            System.out.println(Arrays.toString(new long[]{left, right, bottom, top}));
        }
    }

    private static String tree(Block b, int[] filters, int[][] potential) {
        if (++checks > 256) throw new IllegalStateException("sample node limit exceeded");
        int[] action = ProofGrading.main(1, true, filters, potential, b);
        if (action[0] == 1) {
            if (EliminateOutsideOmega.main(b) > 0 || EliminateInsideOmega0.main(b))
                throw new IllegalStateException("unexpected region leaf in these two samples");
            if (filters[2] == 1 && EliminateInsideUpsilon.main(b)) {
                ++special;
                return "S";
            }
            ++energy;
            return "E";
        }
        int component = action[1];
        int children = component == 0 ? 2 : 4;
        if (children == 2) ++bifurcations; else ++quarters;
        StringBuilder result = new StringBuilder("(" + component);
        for (int k = 0; k < children; ++k) result.append(" ").append(tree(child(b, component, k), filters, potential));
        return result.append(")").toString();
    }

    public static void main(String[] args) {
        if (args.length == 0 || !(args[0].equals("g4") || args[0].equals("g10sharp")))
            throw new IllegalArgumentException("expected g4 or g10sharp and its path");
        boolean isSharp = args[0].equals("g10sharp");
        int[] filters = {1, 1, isSharp ? 1 : 0, 0, 0};
        int[][] potential = isSharp ? new int[][]{{1,10},{13,5},{68,2}} : new int[][]{{1,4},{0,1},{0,1}};
        ControlCanvas.EXTRA = false;
        Block box = Block.initialBox();
        for (int n = 1; n < args.length; ++n) {
            String[] step = args[n].split(":");
            int component = Integer.parseInt(step[0]);
            int position = Integer.parseInt(step[1]);
            int[] action = ProofGrading.main(1, true, filters, potential, box);
            if (action[0] != 0 || action[1] != component)
                throw new IllegalStateException("author route diverges at step " + n + ": " + Arrays.toString(action));
            box = child(box, component, position);
        }
        report(box);
        System.out.println(tree(box, filters, potential));
        System.out.printf("nodes=%d energy=%d special=%d bisect=%d quarter=%d%n",
            checks, energy, special, bifurcations, quarters);
    }
}
